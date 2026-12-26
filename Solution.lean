module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Finset.Interval

public import RowsAdjacent
public import RowsBlind
public import RowsCensus
public import RowsContrast
public import RowsDilation
public import RowsExamples
public import RowsMultiplicity
public import RowsRecovery

/-!
# Infinite records in one family of Stirling columns

For each prime compare two ordered subsequences of Stirling numbers of the second kind
modulo p cubed, at the same turns. Determine the exact coincidence classes and their size
bounds. Then ask which observations of the source identify the original position.
The census and its sharp witness bound stop at 997. The general tests have no upper prime bound.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Palomar.InfiniteRecords

/-- Subtract three from p in ℕ, then divide by two, rounding down. In particular c(2)=0. -/
def c (p : ℕ) := (p-3)/2

/-- The selected Stirling column. Natural subtraction makes the formula valid also at 2 and 3. -/
def column (p : ℕ) := p * (p^3 + c p * p^2 - p - 1) + 1

/-- The number of partitions of an (n+k-1)-element set into k nonempty blocks. -/
def A (k n : ℕ) : ℤ := Nat.stirlingSecond (n+k-1) k

/-- The entire ordered progression of residues modulo p cubed at position t.
Positions run from 1 to p-1. The first turn is j=0. -/
def record (p t j : ℕ) : ZMod (p^3) := A (column p) ((t+(p-1)*j)*p^3)

/-- Extract the coefficient of p squared in the least nonnegative representative. -/
def digit (p : ℕ) (r : ZMod (p^3)) : ZMod p := ↑(r.val / p^2)

/-- The third base-p digit of the sampled Stirling number at turn j. -/
def W (p t j : ℕ) := digit p (record p t j)

/-- A predicted increment in the third digit. Position one has exceptional cancellation. -/
def slope (p t : ℕ) [Fact p.Prime] : ZMod p :=
  if t=1 then 0 else (-(c p:ZMod p)*((c p+t).choose (c p)))/(t:ZMod p)^2

/-- The integer Catalan difference used for ordered pairs 2 ≤ a < b.
Subtraction is in naturals. The solution proves positivity in this range. -/
def gap (a b : ℕ) := 4^(b-a)*b^2*catalan (a-1) - a^2*catalan (b-1)

/-- The interval from 2 to (p+1)/2 for odd primes at least five. -/
def live (p t : ℕ) : Prop := 2 ≤ t ∧ c p+t < p

/-- The neighbor polynomial evaluated at the left position. -/
def quad (a : ℕ) := 7*a^2 + 6*a + 2

/-- The finite set of live positions used for counting. -/
def positions (p : ℕ) := Icc 2 ((p+1)/2)

/-- Number of distinct functions from turns to residues furnished by live positions. -/
def different (p : ℕ) := ((positions p).image (record p)).card

/-- Multiply the sampling index by p, retaining the original column, digit and modulus. -/
def scaled (p t j : ℕ) : ZMod p :=
  digit p (A (column p) ((t+(p-1)*j)*p^4) : ZMod (p^3))

/-- Divide the scaled digit by the first digit and subtract one in the field. -/
def recover (p : ℕ) [Fact p.Prime] (z : ZMod p × ZMod p) : ZMod p := z.2/z.1 - 1

/-- Every positive factor congruent to 1 modulo p-1 has this form. -/
def factor (p d : ℕ) := 1 + (p-1)*d

/-- Read the third digit after multiplying the index by the specified factor. -/
def dilated (p t d j : ℕ) : ZMod p :=
  digit p (A (column p) ((t+(p-1)*j)*p^3*factor p d) : ZMod (p^3))

/-- Rotate a position by r steps, wrapping once on 1 through p-1 when r < p-1. -/
def rot (p t r : ℕ) := if t+r < p then t+r else t+r-(p-1)

/-- A first digit and a scaled digit measured at the same position. -/
def readings (p t j : ℕ) := (W p t 0,scaled p t j)

/-- On a zero first digit, read both digits at the rotated site. Otherwise use the
original scaled digit, padding the unused middle coordinate with zero. -/
def adaptive (p t r j : ℕ) : ZMod p × ZMod p × ZMod p :=
  if W p t 0 = 0 then (0,readings p (rot p t r) j)
  else (W p t 0,0,scaled p t j)

/-- A position with its bounds, for the injectivity and decoding statements. -/
abbrev Site (p : ℕ) := {t : ℕ // 1 ≤ t ∧ t < p}

/-- The three-coordinate observation on admissible positions at rotation r and scaled turn j. -/
def experiment (p r j : ℕ) (t : Site p) := adaptive p t.val r j

variable {p a b t r : ℕ} [Fact p.Prime]

/-- Each sampled third digit is the predicted increment times one plus the turn. -/
theorem digit_formula (hp : 5 ≤ p) (ht : 1 ≤ t) (hu : t < p) (j : ℕ) :
    W p t j = slope p t * (1+j) := by
  exact Elastic.Stirling.Short.Rows.digit_formula hp ht hu j

/-- Equality at turn zero determines equality of the two entire residue streams, at every prime. -/
theorem one_turn_suffices (ha : 1 ≤ a) (ha' : a < p) (hb : 1 ≤ b) (hb' : b < p) :
    record p a = record p b ↔ record p a 0 = record p b 0 := by
  exact Elastic.Stirling.Short.Rows.one_turn_suffices ha ha' hb hb'

/-- Classify every ordered pair. Below five the only admissible pair is at three. -/
theorem all_primes (ha : 1 ≤ a) (hab : a < b) (hb : b < p) :
    record p a = record p b ↔
      p < 5 ∨ (a=1 ∧ p ≤ c p+b) ∨ (2 ≤ a ∧ p ∣ gap a b) := by
  exact Elastic.Stirling.Short.Rows.all_primes ha hab hb

/-- Classify matching streams that are not identically zero. -/
theorem informative_pair (hp : 5 ≤ p) (ha : 1 ≤ a) (hab : a < b) (hb : b < p) :
    (record p a = record p b ∧ record p a ≠ 0) ↔
    2 ≤ a ∧ 2*b ≤ p+1 ∧ p ∣ gap a b := by
  exact Elastic.Stirling.Short.Rows.informative_pair hp ha hab hb

/-- Positions two and three agree precisely at seven. -/
theorem seven_only (hp : 5 ≤ p) :
    record p 2 = record p 3 ↔ p = 7 := by
  exact Elastic.Stirling.Short.Rows.seven_only hp

/-- Starting in the live interval, a neighboring pair agrees exactly at a root of the quadratic. -/
theorem adjacent_iff (hp : 5 ≤ p) (ha : live p a) (hu : a+1 < p) :
    record p a = record p (a+1) ↔ p ∣ quad a := by
  exact Elastic.Stirling.Short.Rows.adjacent_iff hp ha hu

/-- With a live start, the only consecutive triple across all primes starts at four for p=23. -/
theorem triple_iff (hp : 5 ≤ p) (ha : live p a) (hu : a+2 < p) :
    (record p a = record p (a+1) ∧ record p (a+1) = record p (a+2)) ↔
      p=23 ∧ a=4 := by
  exact Elastic.Stirling.Short.Rows.triple_iff hp ha hu

/-- Four consecutive equal streams with a live start are impossible. -/
theorem no_four (hp : 5 ≤ p) (ha : live p a) (hu : a+3 < p) :
    ¬(record p a = record p (a+1) ∧ record p (a+1) = record p (a+2) ∧
       record p (a+2) = record p (a+3)) := by
  exact Elastic.Stirling.Short.Rows.no_four hp ha hu

/-- Across all classes there are at most h+1 matching live pairs at ordinary distance h. -/
theorem equal_at_distance (hp : 5 ≤ p) {h : ℕ} (hl : 1 ≤ h) (hu : h < p) :
    ((positions p).filter (fun x => x+h ∈ positions p ∧
      record p x = record p (x+h))).card ≤ h+1 := by
  exact Elastic.Stirling.Short.Rows.equal_at_distance hp hl hu

/-- Bound the size of any one live class using an integer H whose cube reaches p. -/
theorem multiplicity (hp : 5 ≤ p) (S : Finset ℕ) (hs : S ⊆ positions p)
    (he : ∀ x ∈ S, ∀ y ∈ S, record p x = record p y)
    {H : ℕ} (hH : 1 ≤ H) (hu : H ≤ p) (h3 : p ≤ H^3) :
    2*S.card + 2 ≤ 3*H^2+H := by
  exact Elastic.Stirling.Short.Rows.multiplicity hp S hs he hH hu h3

/-- The number K of distinct live streams satisfies p+3 ≤ 8K²+8K. -/
theorem diversity (hp : 5 ≤ p) :
    p+3 ≤ 8*(different p)^2 + 8*different p := by
  exact Elastic.Stirling.Short.Rows.diversity hp

/-- One extra scaled observation at any turn decodes a live position in the field. -/
theorem decode_scale (hp : 5 ≤ p) (h : live p t) (j : ℕ) :
    recover p (W p t 0,scaled p t j) = (t:ZMod p) := by
  exact Elastic.Stirling.Short.Rows.decode_scale hp h j

/-- Exactly which position-preserving dilations fail to separate a matching pair. -/
theorem dilation_test (hp : 5 ≤ p) (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) (h : record p a = record p b) (d j : ℕ) :
    dilated p a d j = dilated p b d j ↔ a=b ∨ record p a = 0 ∨ p ∣ d := by
  exact Elastic.Stirling.Short.Rows.dilation_test hp ha ha' hb hb' h d j

/-- The number of positions silent before and after rotation is the natural distance to a half-turn. -/
theorem blind_count (hp : 5 ≤ p) {r : ℕ} (hr : r < p-1) :
    ((Icc 1 (p-1)).filter (fun t => ¬live p t ∧ ¬live p (rot p t r))).card =
      ((p-1)/2 - r) + (r - (p-1)/2) := by
  exact Elastic.Stirling.Short.Rows.blind_count hp hr

/-- The adaptive experiment is injective exactly within one step of the half-turn. -/
theorem rotation_test (hp : 5 ≤ p) (hr : r < p-1) (j : ℕ) :
    Function.Injective (experiment p r j) ↔ (p-1)/2 ≤ r+1 ∧ r ≤ (p-1)/2+1 := by
  exact Elastic.Stirling.Short.Rows.rotation_test hp hr j

/-- At a half-turn there exists a decoder on the realized outputs, for every scaled turn. -/
theorem complete_recovery (hp : 5 ≤ p) (j : ℕ) :
    ∃ d : Set.range (experiment p ((p-1)/2) j) → Site p,
      ∀ t, d ⟨experiment p ((p-1)/2) j t,t,rfl⟩ = t := by
  exact Elastic.Stirling.Short.Rows.complete_recovery hp j

/-- For primes from five through 997, only five and eleven lack a matching nonzero pair. -/
theorem census (hp : 5 ≤ p) (hu : p ≤ 997) :
    (∃ a b, 1 ≤ a ∧ a < b ∧ b < p ∧ record p a = record p b ∧ record p a ≠ 0) ↔
      p ≠ 5 ∧ p ≠ 11 := by
  exact Elastic.Stirling.Short.Rows.census hp hu

/-- Every positive case in the stated finite range has a witness by position 79. -/
theorem witness79 (hp : 5 ≤ p) (hu : p ≤ 997) (h₅ : p ≠ 5) (h₁₁ : p ≠ 11) :
    ∃ a b, 1 ≤ a ∧ a < b ∧ b < p ∧ b ≤ 79 ∧ record p a = record p b ∧ record p a ≠ 0 := by
  exact Elastic.Stirling.Short.Rows.witness79 hp hu h₅ h₁₁

/-- Sharpness at 857. Positions 52 and 79 match with a nonzero stream, and all earlier pairs differ. -/
theorem lowest857 :
    (record 857 52 = record 857 79 ∧ record 857 52 ≠ 0) ∧
      ∀ a b, 1 ≤ a → a < b → b < 79 → record 857 a ≠ record 857 b := by
  exact Elastic.Stirling.Short.Rows.lowest857

end Palomar.InfiniteRecords
end
