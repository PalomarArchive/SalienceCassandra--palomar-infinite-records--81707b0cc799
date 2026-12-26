module

public import RowsAll

@[expose] public section

namespace Elastic.Stirling.Short.Rows

def fast : ℕ → ℕ
 | 0 => 1
 | n+1 => 2*(2*n+1)*fast n / (n+2)

lemma fast_ok (n : ℕ) : fast n = catalan n := by
  induction n with
  | zero => simp [fast]
  | succ n ih => rw [fast,ih,←cat_step,Nat.mul_div_cancel_left _ (by omega)]

def fastGap (a b : ℕ) := 4^(b-a)*b^2*fast (a-1) - a^2*fast (b-1)
lemma fastGap_ok (a b : ℕ) : fastGap a b = gap a b := by
  simp only [fastGap,gap,fast_ok]

/-- One certificate per consecutive integer from five to 997.
    A proper divisor of the index certifies a composite.
    A witness a,b is packed as 100a+b, with b ≤ 79. -/
def cert : List ℕ := [
  0,2,203,2,3,2,0,2,206,2,3,2,308,2,507,2,3,2,405,2,5,2,3,2,
  206,2,409,2,3,2,5,2,309,2,3,2,810,2,708,2,3,2,306,2,7,2,3,2,
  407,2,5,2,3,2,204,2,1112,2,3,2,5,2,215,2,3,2,208,2,811,2,3,2,
  7,2,409,2,3,2,304,2,5,2,3,2,910,2,7,2,3,2,5,2,213,2,3,2,
  507,2,615,2,3,2,207,2,822,2,3,2,1115,2,5,2,3,2,7,2,11,2,3,2,
  5,2,1011,2,3,2,208,2,7,2,3,2,1013,2,817,2,3,2,11,2,5,2,3,2,
  2733,2,711,2,3,2,5,2,1020,2,3,2,7,2,2627,2,3,2,1318,2,13,2,3,2,
  814,2,5,2,3,2,832,2,1924,2,3,2,5,2,11,2,3,2,316,2,205,2,3,2,
  1214,2,1219,2,3,2,7,2,5,2,3,2,11,2,731,2,3,2,5,2,7,2,3,2,
  13,2,715,2,3,2,1930,2,421,2,3,2,1222,2,5,2,3,2,307,2,323,2,3,2,
  5,2,13,2,3,2,924,2,11,2,3,2,2132,2,7,2,3,2,1519,2,5,2,3,2,
  847,2,1726,2,3,2,5,2,314,2,3,2,621,2,312,2,3,2,7,2,17,2,3,2,
  1931,2,5,2,3,2,13,2,7,2,3,2,5,2,3033,2,3,2,3144,2,1620,2,3,2,
  3449,2,11,2,3,2,17,2,5,2,3,2,7,2,2130,2,3,2,5,2,305,2,3,2,
  11,2,7,2,3,2,3343,2,710,2,3,2,833,2,5,2,3,2,828,2,19,2,3,2,
  5,2,226,2,3,2,7,2,1038,2,3,2,13,2,2842,2,3,2,726,2,5,2,3,2,
  417,2,17,2,3,2,5,2,1922,2,3,2,2230,2,13,2,3,2,11,2,816,2,3,2,
  7,2,5,2,3,2,1852,2,1314,2,3,2,5,2,7,2,3,2,329,2,1038,2,3,2,
  19,2,334,2,3,2,2328,2,5,2,3,2,745,2,11,2,3,2,5,2,725,2,3,2,
  3132,2,3031,2,3,2,916,2,7,2,3,2,11,2,5,2,3,2,424,2,13,2,3,2,
  5,2,2021,2,3,2,2939,2,17,2,3,2,7,2,2328,2,3,2,1324,2,5,2,3,2,
  1066,2,7,2,3,2,5,2,11,2,3,2,3244,2,1239,2,3,2,17,2,23,2,3,2,
  13,2,5,2,3,2,7,2,1213,2,3,2,5,2,1734,2,3,2,19,2,7,2,3,2,
  3856,2,13,2,3,2,1721,2,5,2,3,2,3948,2,1653,2,3,2,5,2,1938,2,3,2,
  7,2,11,2,3,2,2223,2,19,2,3,2,3242,2,5,2,3,2,1338,2,622,2,3,2,
  5,2,2846,2,3,2,13,2,228,2,3,2,617,2,2437,2,3,2,7,2,5,2,3,2,
  17,2,4357,2,3,2,5,2,7,2,3,2,529,2,2122,2,3,2,2637,2,11,2,3,2,
  323,2,5,2,3,2,1017,2,1531,2,3,2,5,2,23,2,3,2,11,2,729,2,3,2,
  2044,2,7,2,3,2,3941,2,5,2,3,2,13,2,2939,2,3,2,5,2,17,2,3,2,
  2339,2,19,2,3,2,7,2,1718,2,3,2,23,2,5,2,3,2,2540,2,7,2,3,2,
  5,2,220,2,3,2,17,2,753,2,3,2,11,2,657,2,3,2,2730,2,5,2,3,2,
  7,2,3140,2,3,2,5,2,234,2,3,2,2253,2,7,2,3,2,13,2,1748,2,3,2,
  3135,2,5,2,3,2,19,2,11,2,3,2,5,2,2745,2,3,2,7,2,13,2,3,2,
  4855,2,17,2,3,2,11,2,5,2,3,2,836,2,248,2,3,2,5,2,19,2,3,2,
  1736,2,617,2,3,2,1745,2,3843,2,3,2,7,2,5,2,3,2,2941,2,29,2,3,2,
  5,2,7,2,3,2,23,2,1013,2,3,2,5279,2,1228,2,3,2,1520,2,5,2,3,2,
  11,2,13,2,3,2,5,2,2030,2,3,2,1920,2,313,2,3,2,2637,2,7,2,3,2,
  19,2,5,2,3,2,29,2,17,2,3,2,5,2,5467,2,3,2,2529,2,11,2,3,2,
  7,2,310,2,3,2,13,2,5,2,3,2,1322,2,7,2,3,2,5,2,1421,2,3,2,
  4153,2,23,2,3,2,246,2,13,2,3,2,824,2,5,2,3,2,7,2,31,2,3,2,
  5,2,6269,2,3,2,315,2,7,2,3,2,309,2,11,2,3,2,1525,2,5,2,3,2,
  23,2,329,2,3,2,5,2,1843]

def valid (p a b : ℕ) : Prop :=
  2 ≤ a ∧ a < b ∧ 2*b ≤ p+1 ∧ b ≤ 79 ∧ p ∣ fastGap a b

instance (p a b : ℕ) : Decidable (valid p a b) := by unfold valid;infer_instance

def step (p w : ℕ) := decide
  (p = 5 ∨ p = 11 ∨ (2 ≤ w ∧ w < p ∧ w ∣ p) ∨ valid p (w/100) (w%100))

def covers : ℕ → List ℕ → Bool
  | m, [] => decide (997 < m)
  | m, w::ws => step m w && covers (m+1) ws

set_option maxRecDepth 4096 in
theorem cover : covers 5 cert = true := by decide +kernel

lemma get_cert {p m : ℕ} {L : List ℕ} (h : covers m L = true)
    (hl : m ≤ p) (hu : p ≤ 997) : ∃ w, step p w = true := by
  induction L generalizing m with
  | nil =>
    have := of_decide_eq_true (show decide (997<m)=true from h)
    omega
  | cons w ws ih =>
    rw [covers,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with rfl | e
    · exact ⟨w,h.1⟩
    exact ih h.2 e

def misses (p n : ℕ) := (List.range n).all fun b =>
   (List.range b).all fun a => decide (2 ≤ a → ¬p ∣ fastGap a b)

theorem small_misses : misses 5 4 = true ∧ misses 11 7 = true := by decide +kernel

lemma missed {p n a b : ℕ} (hm : misses p n = true) (ha : 2 ≤ a) (hab : a<b) (hb : b<n) :
    ¬p ∣ gap a b := by
  have h₁ := List.all_eq_true.mp hm b (List.mem_range.mpr hb)
  have h₂ := List.all_eq_true.mp h₁ a (List.mem_range.mpr hab)
  rw [← fastGap_ok]
  exact of_decide_eq_true h₂ ha

variable {p : ℕ} [Fact p.Prime]

theorem witness79 (hp : 5 ≤ p) (hu : p ≤ 997) (h₅ : p ≠ 5) (h₁₁ : p ≠ 11) :
    ∃ a b, 1 ≤ a ∧ a < b ∧ b < p ∧ b ≤ 79 ∧ record p a = record p b ∧ record p a ≠ 0 := by
  obtain ⟨w,hw⟩ := get_cert cover hp hu
  unfold step at hw
  rcases of_decide_eq_true hw with he|he|⟨h₁,h₂,h₃⟩|hv
  · exact (h₅ he).elim
  · exact (h₁₁ he).elim
  · rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ h₃ with he|he <;> omega
  rw [valid,fastGap_ok] at hv
  obtain ⟨ha,hab,hb,h79,hg⟩ := hv
  exact ⟨w/100,w%100,by omega,hab,by omega,h79,
    (informative_pair hp (by omega) hab (by omega)).mpr ⟨ha,hb,hg⟩⟩

theorem census (hp : 5 ≤ p) (hu : p ≤ 997) :
    (∃ a b, 1 ≤ a ∧ a < b ∧ b < p ∧ record p a = record p b ∧ record p a ≠ 0) ↔
      p ≠ 5 ∧ p ≠ 11 := by
  constructor
  · rintro ⟨a,b,ha,hab,hb,he⟩
    obtain ⟨ha',hb',hd⟩ := (informative_pair hp ha hab hb).mp he
    constructor
    · rintro rfl
      exact missed small_misses.1 ha' hab (by omega) hd
    · rintro rfl
      exact missed small_misses.2 ha' hab (by omega) hd
  rintro ⟨h₅,h₁₁⟩
  obtain ⟨a,b,ha,hab,hb,_,he⟩ := witness79 hp hu h₅ h₁₁
  exact ⟨a,b,ha,hab,hb,he⟩

end Elastic.Stirling.Short.Rows

namespace Elastic.Stirling.Short.Rows

set_option maxRecDepth 4096 in
theorem miss857 : misses 857 79 = true := by decide +kernel

theorem lowest857 :
    letI : Fact (Nat.Prime 857) := ⟨by decide +kernel⟩
    (record 857 52 = record 857 79 ∧ record 857 52 ≠ 0) ∧
      ∀ a b, 1 ≤ a → a < b → b < 79 → record 857 a ≠ record 857 b := by
  let : Fact (Nat.Prime 857) := ⟨by decide +kernel⟩
  constructor
  · apply (informative_pair (p:=857) (a:=52) (b:=79) (by decide)
      (by decide) (by decide) (by decide)).mpr
    rw [← fastGap_ok]
    decide +kernel
  intro a b ha hab hb he
  rcases ha.eq_or_lt with ha|ha
  · subst a
    have h := (first_test (p:=857) (b:=b) (by decide) (by omega) (by omega)).mp he
    unfold c at h
    omega
  exact missed miss857 ha hab hb ((pair_test (p:=857) (by decide) ha hab (by omega)).mp he)

end Elastic.Stirling.Short.Rows
