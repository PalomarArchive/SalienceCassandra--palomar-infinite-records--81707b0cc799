module

public import StirlingShift
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Elastic.Stirling.Short.Center
open Finset Polynomial
noncomputable section

def strip (R : Type) [CommRing R] (p q m : ℕ) : R[X] :=
  ∏ i ∈ range m, (1 - C (↑(p*q+(i+1):ℕ):R)*X)

lemma strip_degree (R : Type) [CommRing R] (p q m : ℕ) :
    (strip R p q m).natDegree ≤ m := by
  apply le_trans (natDegree_prod_le _ _)
  calc
    _ ≤ ∑ _i ∈ range m, (1:ℕ) := by
      refine sum_le_sum fun i _ => le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · simp
      · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    _ = m := by simp

variable {p : ℕ} [Fact p.Prime]

lemma rev_block (m : ℕ) : reflect m (block p 0 m) = strip (ZMod p) p 0 m := by
  induction m with
  | zero => simp [strip,block]
  | succ m ih =>
    have h : (block p 0 m).natDegree ≤ m := by
      unfold block
      apply le_trans (natDegree_prod_le _ _)
      simp only [natDegree_X_sub_C,sum_const,card_range,smul_eq_mul,mul_one,le_refl]
    have he : reflect 1 (X : (ZMod p)[X]) = 1 := by
      simp
    have hx : block p 0 (m+1) = block p 0 m * (X - C (↑(0+m+1:ℕ):ZMod p)) := by
      unfold block;rw [prod_range_succ]
    rw [hx,reflect_mul _ _ h (natDegree_X_sub_C _).le,ih,reflect_sub,he,reflect_C]
    unfold strip
    rw [prod_range_succ]
    simp

lemma mod_block (q : ℕ) :
    strip (ZMod p) p q (p-1) = 1-X^(p-1) := by
  have hp : p.Prime := Fact.out
  have hx (n : ℕ) (hn : n ≤ p) : reflect p (X^n : (ZMod p)[X]) = X^(p-n) := by
    simp [revAt_le hn]
  have ht := rev_block (p:=p) p
  rw [full_block,reflect_sub,hx _ le_rfl,show (X : (ZMod p)[X]) = X^1 by simp,
    hx _ hp.pos] at ht
  have hs : strip (ZMod p) p 0 p =
      strip (ZMod p) p 0 (p-1) * (1 - C (p:ZMod p)*X) := by
    unfold strip
    conv => lhs; arg 1; rw [← Nat.sub_add_cancel hp.pos]
    rw [prod_range_succ,Nat.sub_add_cancel hp.pos]
    simp
  rw [hs,ZMod.natCast_self,map_zero,zero_mul,sub_zero,mul_one] at ht
  simpa [strip] using ht.symm

lemma initial (q : ℕ) : ∃ U : ℤ[X], U.natDegree ≤ p-1 ∧
    strip ℤ p q (p-1) = 1-X^(p-1) + C (p:ℤ) * U := by
  let W := strip ℤ p q (p-1) - (1-X^(p-1))
  have hw : W.natDegree ≤ p-1 := by
    apply le_trans (natDegree_sub_le _ _)
    exact max_le (strip_degree _ _ _ _) ((natDegree_sub_le _ _).trans
      (max_le (by simp) (natDegree_X_pow_le _)))
  have hm : W.map (Int.castRingHom (ZMod p)) = 0 := by
    have h := mod_block (p:=p) q
    unfold W
    rw [Polynomial.map_sub,sub_eq_zero]
    simpa [strip,Polynomial.map_prod] using h
  have hd : C (p:ℤ) ∣ W := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congrArg (fun P : (ZMod p)[X] => P.coeff i) hm
    simpa [coeff_map] using h
  obtain ⟨U,hu⟩ := hd
  refine ⟨U,?_,?_⟩
  · have hp : p.Prime := Fact.out
    rw [hu,natDegree_C_mul (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0)] at hw
    exact hw
  · exact (sub_eq_iff_eq_add'.mp hu)

lemma centered_strip {q : ℕ} (hq : 2*q+1=p) :
    ∃ B : (ZMod (p^3))[X], B.natDegree ≤ p ∧
    strip (ZMod (p^3)) p q p = 1-X^(p-1) + (p:(ZMod (p^3))[X]) * B ∧
    2*(p:ZMod (p^3))^2*B.coeff p = (p:ZMod (p^3))^2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨U,hdeg,hU⟩ := initial (p:=p) q
  let V : (ZMod (p^3))[X] := U.map (Int.castRingHom (ZMod (p^3)))
  let F := strip (ZMod (p^3)) p q (p-1)
  have hv : V.natDegree ≤ p-1 := natDegree_map_le.trans hdeg
  have he : F = 1-X^(p-1) + C (p:ZMod (p^3))*V := by
    have h := congrArg (Polynomial.map (Int.castRingHom (ZMod (p^3)))) hU
    simpa [V,F,strip,Polynomial.map_prod] using h
  refine ⟨V - C ((q:ZMod (p^3))+1)*(F*X),?_,?_,?_⟩
  · apply le_trans (natDegree_sub_le _ _)
    apply max_le (hv.trans (Nat.sub_le _ _))
    refine le_trans (natDegree_C_mul_le _ _) ((natDegree_mul_le).trans ?_)
    have hh := strip_degree (ZMod (p^3)) p q (p-1)
    exact (Nat.add_le_add hh natDegree_X_le).trans (by have := hp.pos;omega)
  · have hs : strip (ZMod (p^3)) p q p =
        F * (1-C (↑(p*q+p:ℕ):ZMod (p^3))*X) := by
      unfold F strip
      conv => lhs; arg 1; rw [← Nat.sub_add_cancel hp.pos]
      rw [prod_range_succ,Nat.sub_add_cancel hp.pos]
    rw [hs, he]
    push_cast
    simp only [map_add,map_mul,map_natCast,map_one]
    ring
  · have hn : (p:ZMod (p^3))^3=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
    have hq' : 2*(q:ZMod (p^3))+1=p := by
      simpa using congrArg (fun n : ℕ => (n:ZMod (p^3))) hq
    have hx := coeff_mul_X F (p-1)
    rw [Nat.sub_add_cancel hp.pos] at hx
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hv.trans_lt (by have := hp.pos;omega : p-1 < p)),
      coeff_C_mul,hx,
      he,coeff_add,coeff_sub,coeff_one,coeff_X_pow,coeff_C_mul]
    simp only [ite_eq_right (show p-1≠0 by have := hp.two_le;omega), ite_true]
    linear_combination (p:ZMod (p^3))^2*hq' +
      (1-2*((q:ZMod (p^3))+1)*V.coeff (p-1))*hn

end
end Elastic.Stirling.Short.Center
