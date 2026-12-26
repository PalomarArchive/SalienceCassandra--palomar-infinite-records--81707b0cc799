module

public import RowsScale

@[expose] public section

namespace Elastic.Stirling.Short.Rows
open Digits
variable {p a b : ℕ} [Fact p.Prime]

/-- All positive integer multipliers congruent to 1 modulo the number of positions. -/
def factor (p d : ℕ) := 1 + (p-1)*d

def dilated (p t d j : ℕ) : ZMod p :=
  digit p (A (column p) ((t+(p-1)*j)*p^3*factor p d) : R p)

theorem dilation_formula (hp : 5 ≤ p) {t : ℕ} (ht : 1 ≤ t) (hu : t < p) (d j : ℕ) :
    dilated p t d j = slope p t * (1 + (factor p d:ZMod p)*j + (d:ZMod p)*t) := by
  have e : (t+(p-1)*j)*p^3*factor p d =
      (t+(p-1)*(factor p d*j+d*t))*p^3 := by unfold factor;ring
  rw [dilated,e]
  change W p t (factor p d*j+d*t) = _
  rw [digit_formula hp ht hu,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,add_assoc]

theorem dilation_test (hp : 5 ≤ p) (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) (h : record p a = record p b) (d j : ℕ) :
    dilated p a d j = dilated p b d j ↔ a=b ∨ record p a = 0 ∨ p ∣ d := by
  have e := (whole hp ha ha' hb hb').mp h
  have he : (a:ZMod p) = b ↔ a=b := by
    rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb']
  rw [dilation_formula hp ha ha',dilation_formula hp hb hb',←e,mul_eq_mul_left_iff,
      add_right_inj,mul_eq_mul_left_iff,he,ZMod.natCast_eq_zero_iff,
      silence hp ha ha',←slope_ne_zero hp ha ha']
  simp only [ne_eq,not_not]
  tauto

theorem read_dilation (hp : 5 ≤ p) (ha : live p a) {d : ℕ} (hd : ¬p ∣ d) (j : ℕ) :
    (dilated p a d j / W p a 0 - (1 + (factor p d:ZMod p)*j)) / (d:ZMod p) = a := by
  have hf : (d:ZMod p) ≠ 0 := by rwa [Ne,ZMod.natCast_eq_zero_iff]
  have h₁ : 1 ≤ a := by have := ha.1;omega
  have h₂ : a < p := by have := ha.2;omega
  have hn := (slope_ne_zero hp h₁ h₂).mpr ha
  rw [dilation_formula hp h₁ h₂,digit_formula hp h₁ h₂,Nat.cast_zero,add_zero,
      mul_one,mul_div_cancel_left₀ _ hn,add_sub_cancel_left,mul_div_cancel_left₀ _ hf]

omit [Fact p.Prime] in
theorem scale_specializes (hp : 5 ≤ p) (t j : ℕ) : dilated p t 1 j = scaled p t j := by
  have e : factor p 1 = p := by simp only [factor,mul_one];omega
  rw [dilated,e,mul_assoc,← pow_succ,scaled]

end Elastic.Stirling.Short.Rows
