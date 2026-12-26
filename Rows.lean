module

public import ShortResidueLaw

@[expose] public section

namespace Elastic.Stirling.Short.Rows
open Digits
variable {p : ℕ} [Fact p.Prime]

/-- The stream consists of the actual Stirling readings modulo p cubed.
    The order of samples and the first turn are part of the observation. -/
def record (p t j : ℕ) : R p := A (column p) ((t+(p-1)*j)*p^3)

def slope (p t : ℕ) [Fact p.Prime] : ZMod p :=
  if t=1 then 0 else (-(c p:ZMod p)*((c p+t).choose (c p)))/(t:ZMod p)^2

def live (p t : ℕ) : Prop := 2 ≤ t ∧ c p+t < p

lemma nz {t : ℕ} (ht : 1 ≤ t) (hu : t < p) : (t:ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun h => (not_le.mpr hu) (Nat.le_of_dvd ht h)

lemma cnz (hp : 5 ≤ p) : (c p:ZMod p) ≠ 0 := by
  have := hc hp
  exact nz (by omega) (by omega)

lemma slope_scale {t : ℕ} (ht : 2 ≤ t) (hu : t < p) :
    slope p t * (t:ZMod p)^2 = -(c p:ZMod p)*((c p+t).choose (c p)) := by
  rw [slope,ite_eq_right (by omega : ¬ t=1),div_mul_cancel₀ _ (pow_ne_zero _ (nz (by omega) hu))]

lemma slope_ne_zero (hp : 5 ≤ p) {t : ℕ} (ht : 1 ≤ t) (hu : t < p) :
    slope p t ≠ 0 ↔ live p t := by
  rcases ht.eq_or_lt with h|h
  · subst t;simp [slope,live]
  have e := slope_scale h hu
  rw [Ne,← mul_eq_zero_iff_right (pow_ne_zero 2 (nz ht hu)),e,mul_eq_zero,
      neg_eq_zero,active hp hu]
  simp only [cnz hp,false_or,not_le,live,show 2 ≤ t by omega,true_and]

lemma encoded (hp : 5 ≤ p) {t : ℕ} (ht : 1 ≤ t) (hu : t < p) (j : ℕ) :
    record p t j = (p:R p)^2 * ↑(slope p t * (1+j)).val := by
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [record,first_class hp]
    simp [slope]
  apply ((unit (nz ht hu)).pow 2).mul_left_cancel
  rw [record,class_formula hp h hu,mul_left_comm ((t:R p)^2),same]
  simp only [map_mul,map_neg,map_natCast,map_add,map_one,map_pow,ZMod.natCast_zmod_val]
  rw [← mul_assoc,mul_comm ((t:ZMod p)^2),slope_scale h hu]

theorem compare_turns (hp : 5 ≤ p) {a b : ℕ} (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) (i j : ℕ) :
    record p a i = record p b j ↔ slope p a * (1+i) = slope p b * (1+j) := by
  rw [encoded hp ha ha',encoded hp hb hb',same,map_natCast,map_natCast,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem aligned (hp : 5 ≤ p) {a b : ℕ} (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) (j : ℕ) :
    record p a j = record p b j ↔ slope p a = slope p b ∨ p ∣ j+1 := by
  rw [compare_turns hp ha ha' hb hb',mul_eq_mul_right_iff,
      ←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,add_comm (j:ZMod p)]

theorem whole (hp : 5 ≤ p) {a b : ℕ} (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) :
    record p a = record p b ↔ slope p a = slope p b := by
  constructor
  · intro e
    have h := (compare_turns hp ha ha' hb hb' 0 0).mp (congrFun e 0)
    simpa using h
  · intro h;funext j; exact (aligned hp ha ha' hb hb' j).mpr (Or.inl h)

theorem first_observation (hp : 5 ≤ p) {a b : ℕ} (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) :
    record p a = record p b ↔ record p a 0 = record p b 0 := by
  rw [whole hp ha ha' hb hb',compare_turns hp ha ha' hb hb']
  simp

theorem silence (hp : 5 ≤ p) {t : ℕ} (ht : 1 ≤ t) (hu : t < p) :
    record p t = 0 ↔ ¬live p t := by
  rw [← slope_ne_zero hp ht hu,ne_eq,not_not]
  constructor
  · intro h
    have e := congrFun h 0
    rw [encoded hp ht hu,Pi.zero_apply,Digits.zero,map_natCast,
        ZMod.natCast_zmod_val] at e
    simpa using e
  · intro h;funext j;rw [encoded hp ht hu,h];simp

theorem binomial_test (hp : 5 ≤ p) {a b : ℕ} (ha : 2 ≤ a) (ha' : a < p)
    (hb : 2 ≤ b) (hb' : b < p) :
    record p a = record p b ↔
    (b:ZMod p)^2*((c p+a).choose (c p):ZMod p) =
    (a:ZMod p)^2*((c p+b).choose (c p):ZMod p) := by
  rw [whole hp (by omega) ha' (by omega) hb',slope,slope,
      ite_eq_right (by omega : ¬a=1),ite_eq_right (by omega : ¬b=1),
      div_eq_div_iff (pow_ne_zero _ (nz (by omega) ha')) (pow_ne_zero _ (nz (by omega) hb')),
      mul_assoc,mul_assoc,mul_right_inj' (neg_ne_zero.mpr (cnz hp))]
  ring_nf

end Elastic.Stirling.Short.Rows
