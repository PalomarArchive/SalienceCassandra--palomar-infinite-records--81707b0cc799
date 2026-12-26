module

public import ShortConclusion
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

namespace Elastic.Stirling.Short.Digits
open Polynomial Finset
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma pair_sample (hp : 5 ≤ p) {t : ℕ} (ht : 3 ≤ t) (ht' : t < p) (j : ℕ)
    (Q : (R p)[X]) (hQ : Q.coeff 0 = 0) (F : ℕ → R p) :
    sample p (t+(p-1)*z p t j) Q F =
       Q.coeff t * F (z p t j) + Q.coeff (t+(p-1))*F (z p t j-1) := by
  let n := t+(p-1)*z p t j
  have hn : n = t+(p-1)*z p t j := rfl
  have hn' : 2*p ≤ n := (large_z hp (t:=t) (by omega) j).2
  let a : Finset ℕ := {t,t+(p-1)}
  have sub : a ⊆ range (2*p+1) := by
    intro i hi
    simp only [a,mem_insert,mem_singleton] at hi
    rw [mem_range];omega
  unfold sample
  rw [← sum_subset sub (by
    intro i hi hu
    have hi' := mem_range.mp hi
    by_cases he : i=0
    · rw [he,hQ,zero_mul]
    have h : ¬ p-1 ∣ n-i := fun h => hu (by
      simp only [a,mem_insert,mem_singleton]
      have := residue hp (by omega) ht' hn hn' (by omega) (by omega) h
      omega)
    exact mul_eq_zero_of_right _ (ite_eq_right h))]
  have get (i k : ℕ) (h : n-i=(p-1)*k) :
      (if (p-1) ∣ n-i then F ((n-i)/(p-1)) else 0) = F k := by
    rw [h,ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by omega)]
  have h0 : n-t=(p-1)*z p t j := by omega
  have h1 : n-(t+(p-1))=(p-1)*(z p t j-1) := by rw [Nat.mul_sub,Nat.mul_one];omega
  unfold a
  rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
  exact congrArg₂ (·+·) (congrArg (Q.coeff t * ·) (get _ _ h0))
    (congrArg (Q.coeff (t+(p-1)) * ·) (get _ _ h1))

lemma other_reading (hp : 5 ≤ p) {t : ℕ} (ht : 2 ≤ t) (ht' : t < p)
    {P G : (R p)[X]} (s : Setup p P G) (j : ℕ) :
    reading p P G t j = T p (z p t j) := by
  rcases ht.eq_or_lt with e|h
  · subst t;exact second_reading hp s j
  have hv : (t:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => (not_le.mpr ht') (Nat.le_of_dvd (by omega) hd)
  have ht2 := van_product ((unit hv).pow 2) (many_digit hp (by omega) ht' j)
    (s.eq (t-1) (by omega))
  have a := uvan (j:=j) (i:=0) hp (by omega) ht' (by omega)
  have b := uvan (j:=j) (i:=1) hp (by omega) ht' (by omega)
  rw [Nat.sub_zero] at a
  have hx : (X*P).coeff t=P.coeff (t-1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using coeff_X_mul P (t-1)
  have hd := bound hp s
  unfold reading
  rw [pair_sample hp h ht' j _ (by simp),pair_sample hp h ht' j _ (by simp [mul_assoc]),hx,ht2,
    coeff_eq_zero_of_natDegree_lt (p:=X*P) (n:=t+(p-1)) (by omega)]
  linear_combination -(X*P*G).coeff t*a - (X*P*G).coeff (t+(p-1))*b

theorem first_class (hp : 5 ≤ p) (j : ℕ) :
    (A (column p) ((1+(p-1)*j)*p^3):R p) = 0 := by
  obtain ⟨P,G,s,hs⟩ := complete_samples hp
  have h := (hs 1 j le_rfl).trans (first_reading hp s j)
  rw [sample_index hp,show 1*p^3+(p-1)*p^3*j=(1+(p-1)*j)*p^3 by ring] at h
  exact h

theorem class_formula (hp : 5 ≤ p) {t : ℕ} (ht : 2 ≤ t) (ht' : t < p) (j : ℕ) :
    (t:R p)^2 * (A (column p) ((t+(p-1)*j)*p^3):R p) =
      (p:R p)^2 * (-(c p:R p)*((c p+t).choose (c p))*(1+j)) := by
  obtain ⟨P,G,s,hs⟩ := complete_samples hp
  have h := (hs t j (by omega)).trans (other_reading hp ht ht' s j)
  rw [sample_index hp,show t*p^3+(p-1)*p^3*j=(t+(p-1)*j)*p^3 by ring] at h
  rw [h]
  exact many_digit hp (by omega) ht' j

lemma active (hp : 5 ≤ p) {t : ℕ} (ht : t < p) :
    ((c p+t).choose (c p):ZMod p) = 0 ↔ p ≤ c p+t := by
  have hc' := hc hp
  rw [ZMod.natCast_eq_zero_iff]
  have e := Nat.choose_mul_factorial_mul_factorial (n:=c p+t) (k:=c p) (by omega)
  rw [Nat.add_sub_cancel_left] at e
  have hpr : p.Prime := Fact.out
  conv_rhs => rw [← hpr.dvd_factorial,← e,hpr.dvd_mul,hpr.dvd_mul,hpr.dvd_factorial,
    hpr.dvd_factorial]
  simp [show ¬p ≤ c p by omega,show ¬p ≤ t by omega]

theorem same_class (hp : 5 ≤ p) {t : ℕ} (ht : 1 ≤ t) (ht' : t < p) (a b : ℕ) :
    (A (column p) ((t+(p-1)*a)*p^3):R p) =
      (A (column p) ((t+(p-1)*b)*p^3):R p) ↔
      t=1 ∨ p ≤ c p+t ∨ a ≡ b [MOD p] := by
  rcases ht.eq_or_lt with ht|ht
  · subst t; simp [first_class hp]
  have cp := hc hp
  have nz (v : ℕ) (hv : 0 < v) (hv' : v < p) : (v:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le.mpr hv') (Nat.le_of_dvd hv h)
  have u := (unit (nz t (by omega) ht')).pow 2
  rw [← u.mul_right_inj, class_formula hp ht ht',class_formula hp ht ht',same]
  simp only [map_mul,map_neg,map_natCast,map_add,map_one]
  rw [mul_eq_mul_left_iff,add_right_inj,ZMod.natCast_eq_natCast_iff,mul_eq_zero,neg_eq_zero,
    active hp ht']
  simp only [nz (c p) (by omega) (by omega),show ¬t=1 by omega,false_or]
  tauto

theorem fourth_witness_iff (hp : 5 ≤ p) {t j : ℕ} (ht : 1 ≤ t) (ht' : t < p)
    {m : ℕ} (hm : m=t+(p-1)*j) :
    (¬(p:ℤ)^3 ∣ A (column p) (m*p^4) - A (column p) (m*p^3)) ↔
      2 ≤ t ∧ c p+t < p ∧ ¬p ∣ m := by
  have he : m*p^4 = (t+(p-1)*(j+m))*p^3 := by
    rw [show t+(p-1)*(j+m)=p*m by
      rw [Nat.mul_add,←add_assoc,←hm,Nat.add_comm m,←Nat.succ_mul (p-1) m,
        show (p-1).succ=p by omega]]
    ring
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero,he]
  have hn : j+m ≡ j [MOD p] ↔ p ∣ m := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_add,add_eq_left,ZMod.natCast_eq_zero_iff]
  conv_lhs => arg 1; rhs; rw [hm]
  rw [same_class hp ht ht',hn]
  omega

omit [Fact p.Prime] in
theorem coordinates (hp : 5 ≤ p) {m : ℕ} (hm : 0 < m) :
    ∃ t j : ℕ, 1 ≤ t ∧ t < p ∧ m=t+(p-1)*j := by
  have h := Nat.mod_lt (m-1) (by omega : 0 < p-1)
  have e := Nat.mod_add_div (m-1) (p-1)
  exact ⟨(m-1)%(p-1)+1,(m-1)/(p-1),by omega,by omega,by omega⟩

end Elastic.Stirling.Short.Digits
