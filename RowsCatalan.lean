module

public import ShortResidueLaw
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

@[expose] public section

namespace Elastic.Stirling.Short.Rows

lemma cat_step (n : ℕ) :
    (n+2)*catalan (n+1) = 2*(2*n+1)*catalan n := by
  apply Nat.mul_left_cancel (Nat.succ_pos n)
  have he := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom,← succ_mul_catalan_eq_centralBinom] at he
  calc
    _ = (n+1)*((n+1+1)*catalan (n+1)) := rfl
    _ = 2*(2*n+1)*((n+1)*catalan n) := he
    _ = _ := by rw [Nat.succ_eq_add_one];ring

lemma positive_cat (n : ℕ) : 0 < catalan n := by
  have h := Nat.centralBinom_pos n
  rw [← succ_mul_catalan_eq_centralBinom] at h
  exact (Nat.pos_of_mul_pos_left h)

lemma cat_lt_four (n : ℕ) : catalan (n+1) < 4*catalan n := by
  apply Nat.lt_of_mul_lt_mul_left (a:=n+2)
  rw [cat_step,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (positive_cat _)

lemma cat_compare {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    catalan (b-1) ≤ 4^(b-a)*catalan (a-1) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hs := cat_lt_four (b-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hs
    rw [Nat.add_sub_cancel,show b+1-a=b-a+1 by omega,pow_succ',mul_assoc]
    exact le_trans hs.le (Nat.mul_le_mul_left _ ih)

def gap (a b : ℕ) := 4^(b-a) * b^2 * catalan (a-1) - a^2 * catalan (b-1)

theorem gap_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : 0 < gap a b := by
  apply Nat.sub_pos_of_lt
  calc
    _ < b^2 * catalan (b-1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hab (by decide)) (positive_cat _)
    _ ≤ b^2 * (4^(b-a) * catalan (a-1)) :=
      Nat.mul_le_mul_left _ (cat_compare ha hab.le)
    _ = _ := by ring

variable {p : ℕ} [Fact p.Prime]

theorem cat_identity {t : ℕ} (hp : 5 ≤ p) (ht : 1 ≤ t) (ht' : t < p) :
    (4:ZMod p)^t * ((c p+t).choose (c p):ZMod p) = -2 * ↑(catalan (t-1)) := by
  have he := congrArg (Nat.cast (R:=ZMod p)) (Digits.hc hp)
  push_cast at he
  rw [ZMod.natCast_self] at he
  induction t,ht using Nat.le_induction with
  | base =>
    rw [Nat.choose_succ_self_right,pow_one,Nat.sub_self,catalan_zero]
    push_cast
    linear_combination 2*he
  | succ t ht ih =>
    have hi := ih (by omega)
    have hn : ((t+1:ℕ):ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun h => (not_le.mpr ht') (Nat.le_of_dvd (Nat.succ_pos t) h)
    have hst : ((t+1:ℕ):ZMod p) * (catalan t:ZMod p) =
        (4*(t:ZMod p)-2)*↑(catalan (t-1)) := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      have h := congrArg (Nat.cast (R:=ZMod p)) (cat_step t)
      rw [Nat.succ_sub_one]
      push_cast at h ⊢
      linear_combination h
    have hb := Nat.choose_mul_succ_eq (c p+t) (c p)
    rw [Nat.add_assoc,Nat.add_sub_cancel_left] at hb
    have hf := congrArg (Nat.cast (R:=ZMod p)) hb
    simp only [Nat.cast_mul] at hf
    apply mul_left_cancel₀ hn
    rw [Nat.add_sub_cancel, pow_succ]
    have hv : 4*(↑(c p+(t+1):ℕ):ZMod p)=4*t-2 := by
      push_cast
      linear_combination 2*he
    calc
      _ = (4:ZMod p)^t * 4 * (↑((c p+(t+1)).choose (c p)) * ↑(t+1:ℕ)) := by ring
      _ = ((4:ZMod p)^t * ↑((c p+t).choose (c p))) * (4*↑(c p+(t+1):ℕ)) := by
        rw [← hf]; ring
      _ = _ := by rw [hi,hv];linear_combination 2*hst


theorem gap_iff {a b : ℕ} (hp : 5 ≤ p) (ha : 1 ≤ a) (hab : a < b) (hb : b < p) :
    (b:ZMod p)^2 * ((c p+a).choose (c p):ZMod p) =
        (a:ZMod p)^2 * ((c p+b).choose (c p):ZMod p) ↔ p ∣ gap a b := by
  have nz (n : ℕ) (hn : 0 < n) (hn' : n < p) : (n:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le.mpr hn') (Nat.le_of_dvd hn h)
  have h4 : (4:ZMod p) ≠ 0 := by simpa using nz 4 (by omega) (by omega)
  have h2 : (-2:ZMod p) ≠ 0 := by simpa using neg_ne_zero.mpr (nz 2 (by omega) (by omega))
  have e := cat_identity hp ha (lt_trans hab hb)
  have f := cat_identity hp (by omega) hb
  have hsub := Nat.lt_of_sub_pos (gap_pos ha hab)
  rw [← ZMod.natCast_eq_zero_iff,gap,Nat.cast_sub hsub.le,sub_eq_zero]
  push_cast
  conv_lhs => rw [← mul_right_inj' (pow_ne_zero b h4)]
  conv_rhs => rw [← mul_right_inj' h2]
  have hpow : (4:ZMod p)^b = (4:ZMod p)^(b-a) * (4:ZMod p)^a := by
    rw [←pow_add,Nat.sub_add_cancel hab.le]
  have x : (4:ZMod p)^b * ((b:ZMod p)^2 * ((c p+a).choose (c p):ZMod p)) =
      -2 * ((4:ZMod p)^(b-a) * (b:ZMod p)^2 * ↑(catalan (a-1))) := by
    rw [hpow]
    linear_combination (4:ZMod p)^(b-a) * (b:ZMod p)^2 * e
  have y : (4:ZMod p)^b * ((a:ZMod p)^2 * ((c p+b).choose (c p):ZMod p)) =
      -2 * ((a:ZMod p)^2 * ↑(catalan (b-1))) := by
    linear_combination (a:ZMod p)^2 * f
  rw [x,y]

end Elastic.Stirling.Short.Rows
