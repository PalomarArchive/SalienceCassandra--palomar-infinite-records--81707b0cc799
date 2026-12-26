module

public import StirlingShift

@[expose] public section

/-! Short terminal factors over Z/p³. Reversal turns the complete block
into 1 - X^(p-1). The next missing factor is 1 - X modulo p, so all
coefficients through p-2 reduce to one. Removing the final factor before
taking the top coefficient keeps the exact contribution of the p² term. -/
namespace Elastic.Stirling.Short
open Polynomial
noncomputable section

def runProd (q k n : ℕ) : (ZMod q)[X] :=
  ∏ i ∈ Finset.range n, (1 - C (↑(k+i+1 : ℕ) : ZMod q) * X)

lemma run_succ (q k n : ℕ) :
    runProd q k (n+1) =
    runProd q k n * (1 - C (↑(k+n+1 : ℕ) : ZMod q) * X) := by
  unfold runProd
  rw [Finset.prod_range_succ]

lemma run_degree (q k n : ℕ) : (runProd q k n).natDegree ≤ n := by
  induction n with
  | zero => simp [runProd]
  | succ n ih =>
    rw [run_succ]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le

lemma block_degree (q k n : ℕ) : (block q k n).natDegree ≤ n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    unfold block
    rw [Finset.prod_range_succ]
    exact natDegree_mul_le.trans (Nat.add_le_add ih (natDegree_X_sub_C_le _))

lemma run_reflect (q k n : ℕ) :
    runProd q k n = reflect n (block q k n) := by
  induction n with
  | zero => simp [runProd,block,reflect_one]
  | succ n ih =>
    rw [run_succ,ih]
    have e : block q k (n+1) = block q k n * (X - C (↑(k+n+1 : ℕ) : ZMod q)) := by
      unfold block
      rw [Finset.prod_range_succ]
    rw [e, reflect_mul _ _ (block_degree _ _ _) (natDegree_X_sub_C_le _),
      reflect_sub,reflect_one_X,reflect_C,pow_one]

variable {p : ℕ} [Fact p.Prime]

lemma run_full (k : ℕ) : runProd p k p = 1 - X^(p-1) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).pos
  rw [run_reflect,full_block,reflect_sub,reflect_monomial,revAt_le le_rfl,
      Nat.sub_self,pow_zero]
  have e := reflect_monomial (R := ZMod p) p 1
  rw [pow_one,revAt_le hp] at e
  rw [e]

lemma terminal_mod {H k : ℕ} (hp : 5 ≤ p) (hk : k + (p-1) = p^2 * H) :
    runProd p k (p-1) * (1-X) = 1 - X^(p-1) ∧
    runProd p k (p-2) = runProd p k (p-1) := by
  have e : (↑(k+(p-1)+1 : ℕ) : ZMod p) = 1 := by
    rw [hk]
    simp
  have f : (↑(k+(p-2)+1 : ℕ) : ZMod p) = 0 := by
    rw [show k+(p-2)+1 = k+(p-1) by omega,hk]
    simp
  constructor
  · have h := run_succ p k (p-1)
    rw [show p-1+1 = p by omega,run_full,e] at h
    simpa using h.symm
  · have h := run_succ p k (p-2)
    rw [show p-2+1 = p-1 by omega,f] at h
    simpa using h.symm

lemma terminal_coeff {H k : ℕ} (hp : 5 ≤ p) (hk : k + (p-1) = p^2 * H)
    (i : ℕ) (hi : i ≤ p-2) : (runProd p k (p-1)).coeff i = 1 := by
  have e := (terminal_mod hp hk).1
  rw [mul_sub,mul_one] at e
  induction i with
  | zero =>
    have h := congrArg (fun P : (ZMod p)[X] => P.coeff 0) e
    simpa [coeff_X_pow,show 0 ≠ p-1 by omega] using h
  | succ i ih =>
    have h := congrArg (fun P : (ZMod p)[X] => P.coeff (i+1)) e
    simp only [coeff_sub,coeff_mul_X,coeff_one,coeff_X_pow,
      ite_eq_right (show i+1 ≠ p-1 by omega),ite_eq_right (show i+1 ≠ 0 by omega),
      sub_zero,sub_eq_zero] at h
    exact h.trans (ih (by omega))

def reduce₃ (p : ℕ) : ZMod (p^3) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)

lemma run_reduce (k n : ℕ) :
    (runProd (p^3) k n).map (reduce₃ p) = runProd p k n := by
  simp [runProd, Polynomial.map_prod]

lemma times_square (x : ZMod (p^3)) (h : reduce₃ p x = 1) :
    (p : ZMod (p^3))^2 * x = (p : ZMod (p^3))^2 := by
  have hzero : reduce₃ p (x-1) = 0 := by rw [map_sub,h,map_one,sub_self]
  let y := x - 1
  have ey : (↑y.val : ZMod (p^3)) = y := ZMod.natCast_zmod_val y
  have hz : (↑y.val : ZMod p) = 0 := by
    rw [← map_natCast (reduce₃ p),ey]
    exact hzero
  obtain ⟨t,ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
  apply sub_eq_zero.mp
  have g : (p : ZMod (p^3))^2 * y = 0 := by
    rw [← ey,ht,Nat.cast_mul,← mul_assoc,← pow_succ,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
  simpa [y,mul_sub] using g

lemma terminal_top {H k : ℕ} (hp : 5 ≤ p) (hk : k + (p-1) = p^2 * H) :
    (runProd (p^3) k (p-1)).coeff (p-1) = -(p:ZMod (p^3))^2 * (H : ZMod (p^3)) := by
  let Q := runProd (p^3) k (p-2)
  have hQ : (p:ZMod (p^3))^2 * Q.coeff (p-2) = (p:ZMod (p^3))^2 := by
    apply times_square
    rw [← coeff_map]
    unfold Q
    rw [run_reduce,(terminal_mod hp hk).2]
    exact terminal_coeff hp hk _ le_rfl
  have h0 : Q.coeff (p-2+1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (run_degree _ _ _))
  have e : runProd (p^3) k (p-1) = Q * (1 - C (↑(p^2*H : ℕ) : ZMod (p^3)) * X) := by
    have eq := run_succ (p^3) k (p-2)
    rwa [show p-2+1 = p-1 by omega, show k+(p-2)+1 = p^2*H by omega] at eq
  rw [e,mul_sub,mul_one,← mul_assoc,show p-1 = p-2+1 by omega,
    coeff_sub,h0,coeff_mul_X,coeff_mul_C,Nat.cast_mul,Nat.cast_pow,← mul_assoc,
    mul_comm (Q.coeff _),hQ,zero_sub,neg_mul]

theorem short_tail {H k : ℕ} (hp : 5 ≤ p) (hk : k + (p-1) = p^2 * H) :
    ∃ P : (ZMod (p^3))[X],
      (∏ i ∈ Finset.range k, (1 - C (↑(i+1:ℕ):ZMod (p^3)) * X)) * P =
        (∏ i ∈ Finset.range (p^2*H), (1 - C (↑(i+1:ℕ):ZMod (p^3)) * X)) ∧
      P.natDegree ≤ p-1 ∧
      (∀ i, i ≤ p-2 → (p:ZMod (p^3))^2 * P.coeff i = (p:ZMod (p^3))^2) ∧
      P.coeff (p-1) = -(p:ZMod (p^3))^2 * (H : ZMod (p^3)) := by
  refine ⟨runProd (p^3) k (p-1),?_,run_degree _ _ _,?_,terminal_top hp hk⟩
  · rw [← hk,Finset.prod_range_add]
    rfl
  · intro i hi
    apply times_square
    rw [← coeff_map,run_reduce]
    exact terminal_coeff hp hk i hi

end
end Elastic.Stirling.Short
