module

public import Mathlib.Algebra.Polynomial.Roots
public import Rows

@[expose] public section

namespace Elastic.Stirling.Short.Rows
open Polynomial Finset Digits
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def rise (p l h : ℕ) : (ZMod p)[X] :=
  ∏ i ∈ range h, (X + C (↑(l+i+1:ℕ) : ZMod p))

def term (p m l h : ℕ) : (ZMod p)[X] :=
  (X + C (m:ZMod p))^2 * rise p l h

def spacing (p h : ℕ) : (ZMod p)[X] :=
  term p h 0 h - term p 0 (c p) h

omit [Fact p.Prime] in
lemma rise_monic (l h : ℕ) : (rise p l h).Monic := by
  exact monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)

omit [Fact p.Prime] in
lemma term_monic (m l h : ℕ) : (term p m l h).Monic :=
  ((monic_X_add_C _).pow 2).mul (rise_monic l h)

lemma term_degree (m l h : ℕ) : (term p m l h).natDegree = h+2 := by
  rw [term, ((monic_X_add_C _).pow 2).natDegree_mul (rise_monic l h),
      (monic_X_add_C _).natDegree_pow, natDegree_X_add_C, rise,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one,add_comm]

lemma spacing_degree (h : ℕ) : (spacing p h).natDegree ≤ h+1 := by
  have head (m l : ℕ) : (term p m l h).coeff (h+2) = 1 := by
    rw [←term_degree (p:=p) m l h]
    exact term_monic m l h
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [spacing,coeff_sub]
  by_cases e : n = h+2
  · rw [e,head,head,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by rw [term_degree];omega),
    coeff_eq_zero_of_natDegree_lt (by rw [term_degree];omega),sub_self]

lemma rise_ne {x h : ℕ} (hx : x+h < p) : (rise p 0 h).eval (x:ZMod p) ≠ 0 := by
  rw [rise,eval_prod,Finset.prod_ne_zero_iff]
  intro i hi
  rw [eval_add,eval_X,eval_C,←Nat.cast_add]
  have := mem_range.mp hi
  exact nz (by omega) (by omega)

lemma spacing_ne {h : ℕ} (hl : 1 ≤ h) (hu : h < p) : spacing p h ≠ 0 := by
  intro e
  have hx := rise_ne (p:=p) (x:=0) (h:=h) (by omega)
  rw [Nat.cast_zero] at hx
  have he := congrArg (eval (0:ZMod p)) e
  simp [spacing,term] at he
  exact he.elim (nz hl hu) hx

lemma transfer (x h : ℕ) :
    (↑((c p+(x+h)).choose (c p)):ZMod p) * (rise p 0 h).eval (x:ZMod p) =
    (↑((c p+x).choose (c p)):ZMod p) * (rise p (c p) h).eval (x:ZMod p) := by
  induction h with
  | zero => simp [rise]
  | succ h ih =>
    have hb := Nat.choose_mul_succ_eq (c p+(x+h)) (c p)
    rw [Nat.add_assoc,Nat.add_sub_cancel_left] at hb
    have hf := congrArg (Nat.cast (R:=ZMod p)) hb
    simp only [Nat.cast_mul] at hf
    have eq : (↑((c p+(x+(h+1))).choose (c p)):ZMod p) * (↑x + (↑(0+h+1:ℕ):ZMod p)) =
        (↑((c p+(x+h)).choose (c p)):ZMod p) * (↑x+↑(c p+h+1:ℕ)) := by
      rw [← Nat.cast_add, ← Nat.cast_add,show x+(0+h+1)=x+h+1 by omega,
          show x+(c p+h+1)=c p+(x+h+1) by omega]
      exact hf.symm
    have step (l : ℕ) : (rise p l (h+1)).eval (x:ZMod p) =
        (rise p l h).eval (x:ZMod p) * ((x:ZMod p)+↑(l+h+1:ℕ)) := by
      rw [rise,prod_range_succ,eval_mul,eval_add,eval_X,eval_C];rfl
    rw [step,step,mul_left_comm _ ((rise p 0 h).eval _),eq,
        mul_left_comm _ (↑((c p+(x+h)).choose (c p)):ZMod p),←mul_assoc,ih,mul_assoc]

theorem spaced_iff (hp : 5 ≤ p) {x h : ℕ} (hx : live p x) (hu : x+h < p) :
    record p x = record p (x+h) ↔ (spacing p h).IsRoot (x:ZMod p) := by
  have hx' : x < p := by omega
  have nzb : ((c p+x).choose (c p):ZMod p) ≠ 0 := by
    rw [Ne,active hp hx'];exact not_le.mpr hx.2
  rw [binomial_test hp hx.1 hx' (by have := hx.1; omega) hu,
    ←mul_left_inj' (rise_ne hu),mul_assoc,mul_assoc,transfer,IsRoot.def,
    spacing,term,term,eval_sub,sub_eq_zero,eval_mul,eval_mul,eval_pow,eval_pow,
    eval_add,eval_X,eval_C,eval_add,eval_X,eval_C,Nat.cast_zero,add_zero,Nat.cast_add x h]
  rw [mul_left_comm, mul_left_comm _ (↑((c p+x).choose (c p)):ZMod p),mul_right_inj' nzb]

theorem spacing_count (hp : 5 ≤ p) {h : ℕ} (hl : 1 ≤ h) (hu : h < p)
    (B : Finset ℕ) (he : ∀ x ∈ B, live p x ∧ x+h < p ∧ record p x = record p (x+h)) :
    B.card ≤ h+1 := by
  refine le_trans ?_ ((Multiset.toFinset_card_le (spacing p h).roots).trans
    ((card_roots' _).trans (spacing_degree _)))
  refine card_le_card_of_injOn (fun i : ℕ => (i:ZMod p)) ?_ ?_
  · intro x hx
    obtain ⟨a,b,c⟩ := he _ hx
    exact Multiset.mem_toFinset.mpr ((mem_roots (spacing_ne hl hu)).mpr
      ((spaced_iff hp a b).mp c))
  · intro x hx y hy eq
    have ax := (he x hx).2.1
    have ay := (he y hy).2.1
    have e := (ZMod.natCast_eq_natCast_iff x y p).mp eq
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : x < p),Nat.mod_eq_of_lt (by omega : y < p)] at e

end
end Elastic.Stirling.Short.Rows
