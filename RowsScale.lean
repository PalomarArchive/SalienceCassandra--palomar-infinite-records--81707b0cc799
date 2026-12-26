module

public import Rows
public import ElasticDecoder

@[expose] public section

namespace Elastic.Stirling.Short.Rows
open Digits
variable {p t : ℕ} [Fact p.Prime]

/-- Read the coefficient of p^2 in the canonical representative modulo p^3. -/
def digit (p : ℕ) (r : R p) : ZMod p := ↑(r.val / p^2)
def W (p t j : ℕ) : ZMod p := digit p (record p t j)

lemma read_digit (x : ZMod p) : digit p ((p:R p)^2 * ↑x.val) = x := by
  have h := (Fact.out : p.Prime).pos
  have l : p^2*x.val < p^3 := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (by positivity)
  rw [digit,← Nat.cast_pow,← Nat.cast_mul,ZMod.val_natCast,Nat.mod_eq_of_lt l,
      Nat.mul_div_cancel_left _ (by positivity),ZMod.natCast_zmod_val]

theorem digit_formula (hp : 5 ≤ p) (ht : 1 ≤ t) (hu : t < p) (j : ℕ) :
    W p t j = slope p t * (1+j) := by
  rw [W,encoded hp ht hu,read_digit]

theorem digit_stream (hp : 5 ≤ p) {a b : ℕ} (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) :
    W p a = W p b ↔ record p a = record p b := by
  constructor
  · intro h
    rw [whole hp ha ha' hb hb']
    have e := congrFun h 0
    rw [digit_formula hp ha ha',digit_formula hp hb hb'] at e
    simpa using e
  · intro h;funext j;rw [W,W,h]

/-- The input to the column is now multiplied by the prime.
    Every old turn at a fixed position is sent to one residue of the new turn. -/
def scaled (p t j : ℕ) : ZMod p :=
  digit p (A (column p) ((t+(p-1)*j)*p^4):R p)

theorem scale_formula (hp : 5 ≤ p) (ht : 1 ≤ t) (hu : t < p) (j : ℕ) :
    scaled p t j = slope p t * (1+t) := by
  have he : (t+(p-1)*j)*p^4 = (t+(p-1)*(t+p*j))*p^3 := by
    have e : p-1+1=p := by omega
    linear_combination (norm := ring) (t*p^3)*e.symm
  rw [scaled,he]
  change W p t (t+p*j) = _
  rw [digit_formula hp ht hu,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]

def recover (p : ℕ) [Fact p.Prime] (r : ZMod p × ZMod p) : ZMod p := r.2/r.1 - 1

theorem decode_scale (hp : 5 ≤ p) (h : live p t) (j : ℕ) :
    recover p (W p t 0,scaled p t j) = (t:ZMod p) := by
  obtain ⟨ht,hu⟩ := h
  have hn := (slope_ne_zero hp (t:=t) (by omega) (by omega)).mpr ⟨ht,hu⟩
  simp only [recover,digit_formula hp (t:=t) (by omega) (by omega),
             scale_formula hp (t:=t) (by omega) (by omega),Nat.cast_zero,add_zero,mul_one]
  rw [mul_div_cancel_left₀ _ hn,add_comm,add_sub_cancel_right]

theorem decode_two_base (hp : 5 ≤ p) (h : live p t) (i j : ℕ) :
    recover p (W p t (i+1) - W p t i,scaled p t j) = (t:ZMod p) := by
  have ht := h.1
  have hu := h.2
  have e : W p t (i+1) - W p t i = W p t 0 := by
    simp only [digit_formula hp (t:=t) (by omega) (by omega),Nat.cast_add,Nat.cast_one,
      Nat.cast_zero]
    ring
  rw [e,decode_scale hp h]

abbrev Position (p : ℕ) := {x : ℕ // live p x}

def panel (p j : ℕ) (x : Position p) : ZMod p × ZMod p :=
  (W p x.val 0,scaled p x.val j)

theorem panel_injective (hp : 5 ≤ p) (j : ℕ) : Function.Injective (panel p j) := by
  intro x y h
  have e := congrArg (recover p) h
  rw [panel,panel,decode_scale hp x.property,decode_scale hp y.property] at e
  have hx := x.property.2
  have hy := y.property.2
  apply Subtype.ext
  rwa [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt (by omega : x.val < p),
    Nat.mod_eq_of_lt (by omega : y.val < p)] at e

theorem panel_decoder (hp : 5 ≤ p) (j : ℕ) :
    ∃ d : Set.range (panel p j) → Position p, ∀ x, d ⟨panel p j x,x,rfl⟩ = x :=
  (Elastic.decoder_iff (panel p j) id).mp (fun _ _ e => panel_injective hp j e)

theorem scaled_collision (hp : 5 ≤ p) {a b : ℕ}
    (ha : 1 ≤ a) (ha' : a < p) (hb : 1 ≤ b) (hb' : b < p)
    (h : record p a = record p b) (j : ℕ) :
    scaled p a j = scaled p b j ↔ a=b ∨ record p a = 0 := by
  have e := (whole hp ha ha' hb hb').mp h
  have he : (a:ZMod p) = b ↔ a=b := by
    rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb']
  rw [scale_formula hp ha ha',scale_formula hp hb hb',←e,mul_eq_mul_left_iff,
    add_right_inj,he,silence hp ha ha',←slope_ne_zero hp ha ha']
  simp

end Elastic.Stirling.Short.Rows
