module

public import ShortDigits

@[expose] public section

namespace Elastic.Stirling.Short.Digits
open Finset Polynomial
variable {p : ℕ} [Fact p.Prime]

def sample (p n : ℕ) (Q : (R p)[X]) (F : ℕ → R p) : R p :=
  ∑ i ∈ range (2*p+1), Q.coeff i *
    (if (p-1) ∣ n-i then F ((n-i)/(p-1)) else 0)

omit [Fact p.Prime] in
lemma residue {t b n i : ℕ} (hp : 5 ≤ p) (ht : 1 ≤ t) (ht' : t < p)
    (hn : n = t+(p-1)*b) (hn' : 2*p ≤ n) (hi : i ≤ 2*p) (hi0 : t < p-1 ∨ 0 < i)
    (h : p-1 ∣ n-i) : i=t ∨ i=t+(p-1) ∨ i=t+2*(p-1) := by
  obtain ⟨w,hw⟩ := h
  have l : w ≤ b := by
    by_contra! h'
    have he := Nat.mul_le_mul_left (p-1) (show b+1 ≤ w by omega)
    rw [Nat.mul_succ] at he
    omega
  have u : b ≤ w+2 := by
    by_contra! h'
    have he := Nat.mul_le_mul_left (p-1) (show w+3 ≤ b by omega)
    rw [Nat.mul_add,Nat.mul_comm _ 3] at he
    omega
  have e : b=w ∨ b=w+1 ∨ b=w+2 := by omega
  rcases e with e|e|e <;> rw [e] at hn <;> (try simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ 2] at hn) <;> omega

omit [Fact p.Prime] in
lemma three {t b n : ℕ} (hp : 5 ≤ p) (ht : 1 ≤ t) (ht' : t ≤ 2)
    (hn : n = t+(p-1)*b) (hn' : 2*p ≤ n) (_hb : 2 ≤ b)
    (Q : (R p)[X]) (F : ℕ → R p) :
    sample p n Q F = Q.coeff t * F b + Q.coeff (t+(p-1))*F (b-1) +
      Q.coeff (t+2*(p-1))*F (b-2) := by
  let a : Finset ℕ := {t,t+(p-1),t+2*(p-1)}
  have sub : a ⊆ range (2*p+1) := by
    intro i hi
    simp only [a,mem_insert,mem_singleton] at hi
    rw [mem_range];omega
  unfold sample
  rw [← sum_subset sub (by
    intro i hi hu
    have hi' := mem_range.mp hi
    have h : ¬ p-1 ∣ n-i := fun h => hu (by
      simp only [a,mem_insert,mem_singleton]
      exact residue hp ht (by omega) hn hn' (by omega) (by omega) h)
    simp [h])]
  have get (i j : ℕ) (h : n-i=(p-1)*j) :
      (if (p-1) ∣ n-i then F ((n-i)/(p-1)) else 0) = F j := by
    rw [h,ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by omega)]
  have h0 : n-t=(p-1)*b := by omega
  have h1 : n-(t+(p-1))=(p-1)*(b-1) := by rw [Nat.mul_sub,Nat.mul_one]; omega
  have h2 : n-(t+2*(p-1))=(p-1)*(b-2) := by rw [Nat.mul_sub (p-1) b 2,Nat.mul_comm _ 2];omega
  unfold a
  rw [sum_insert (by simp only [mem_insert,mem_singleton];omega),
    sum_insert (by simp only [mem_singleton];omega),sum_singleton,
    get _ _ h0,get _ _ h1,get _ _ h2,add_assoc]

omit [Fact p.Prime] in
lemma large_z (hp : 5 ≤ p) {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    2 ≤ z p t j ∧ 2*p ≤ t+(p-1)*z p t j := by
  have : p ≤ p*(t+p*(t+p*j)) := Nat.le_mul_of_pos_right _ (by omega)
  have hb : 3 ≤ z p t j := by unfold z;omega
  have h := Nat.mul_le_mul_left (p-1) hb
  omega

lemma correction (hp : 5 ≤ p) (j : ℕ) (Q : (R p)[X]) :
    (p:R p)^2 * sample p (1+(p-1)*z p 1 j) Q (U p) =
    -(p:R p)^2 * Q.coeff (2*p-1) * T p (z p 1 j-1) := by
  obtain ⟨hb,hn⟩ := large_z hp (by decide : 1 ≤ 1) j
  rw [three hp (by decide : 1 ≤ 1) (by decide) rfl hn hb,show 1+2*(p-1)=2*p-1 by omega]
  have h0 := uvan (j:=j) (i:=0) hp (by decide : 1 ≤ 1) (by omega) (by decide)
  have h1 := uvan (j:=j) (i:=1) hp (by decide : 1 ≤ 1) (by omega) (by decide)
  have h2 := (prev (p:=p) (z p 1 j) (by omega)).resolve_right (by omega)
  rw [Nat.sub_zero] at h0
  rw [show U p (z p 1 j-2)=U p (z p 1 j-1)-T p (z p 1 j-1) by rw [←h2];ring]
  linear_combination Q.coeff 1 * h0 + (Q.coeff (1+(p-1)) + Q.coeff (2*p-1)) * h1

lemma no_correction (hp : 5 ≤ p) (j : ℕ) (Q : (R p)[X]) :
    (p:R p)^2 * sample p (2+(p-1)*z p 2 j) Q (U p) = 0 := by
  obtain ⟨hb,hn⟩ := large_z hp (by decide : 1 ≤ 2) j
  rw [three hp (by decide : 1 ≤ 2) (by decide) rfl hn hb]
  have h0 := uvan (j:=j) (i:=0) hp (by decide : 1 ≤ 2) (by omega) (by decide)
  have h1 := uvan (j:=j) (i:=1) hp (by decide : 1 ≤ 2) (by omega) (by decide)
  have h2 := uvan (j:=j) (i:=2) hp (by decide : 1 ≤ 2) (by omega) (by decide)
  rw [Nat.sub_zero] at h0
  linear_combination Q.coeff 2*h0 + Q.coeff (2+(p-1))*h1 + Q.coeff (2+2*(p-1))*h2


structure Setup (p : ℕ) (P G : (R p)[X]) : Prop where
  deg : P.natDegree ≤ p-1
  eq : ∀ i, i ≤ p-2 → (p:R p)^2*P.coeff i = (p:R p)^2
  last : P.coeff (p-1) = -(p:R p)^2 * H p
  bound : G.natDegree ≤ p
  lead : 2*(p:R p)^2*G.coeff p = (p:R p)^2*H p

variable {P G : (R p)[X]}

omit [Fact p.Prime] in
lemma bound (hp : 5 ≤ p) (s : Setup p P G) : (X*P).natDegree ≤ p := by
  have h := natDegree_mul_le (p:=X) (q:=P)
  have hx : (X : (R p)[X]).natDegree ≤ 1 := natDegree_X_le
  have := s.deg
  omega

omit [Fact p.Prime] in
lemma last (hp : 5 ≤ p) (s : Setup p P G) :
    2*(p:R p)^2*(X*P*G).coeff (2*p-1) = (p:R p)^2*H p := by
  have e : (p:R p)^3 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  have ht : (C ((p:R p)^2)*(X*P)).natDegree ≤ p-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_C_mul]
    by_cases h : p < n
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (bound hp s) h),mul_zero]
    rw [show n=p-1+1 by omega,coeff_X_mul,s.last]
    linear_combination -(p:R p)*H p * e
  rw [mul_assoc,← coeff_C_mul,← mul_assoc,show 2*p-1=(p-1)+p by omega,
    coeff_mul_add_eq_of_natDegree_le ht s.bound,coeff_C_mul,
    show p-1=p-2+1 by omega,coeff_X_mul,s.eq (p-2) le_rfl,←mul_assoc,s.lead]

noncomputable def reading (p : ℕ) (P G : (R p)[X]) (t j : ℕ) : R p :=
  sample p (t+(p-1)*z p t j) (X*P) (T p) -
    (p:R p)^2 * sample p (t+(p-1)*z p t j) (X*P*G) (U p)

theorem first_reading (hp : 5 ≤ p) (s : Setup p P G) (j : ℕ) :
    reading p P G 1 j = 0 := by
  obtain ⟨hb,hn⟩ := large_z hp (by decide : 1 ≤ 1) j
  have h := bound hp s
  have hv := one_digit hp j
  rw [mul_assoc ((p:R p)^2)] at hv
  have a := van_product (u2 hp) hv (s.eq 0 (by omega))
  unfold reading
  rw [three hp (by decide : 1 ≤ 1) (by decide) rfl hn hb,correction hp,
    coeff_eq_zero_of_natDegree_lt (p:=X*P) (n:=1+2*(p-1)) (by omega),
    show 1+(p-1)=(p-1)+1 by omega,coeff_X_mul P (p-1),s.last,
    coeff_X_mul P 0,a]
  apply (u2 hp).mul_left_cancel
  linear_combination hv + T p (z p 1 j-1) * last hp s

theorem second_reading (hp : 5 ≤ p) (s : Setup p P G) (j : ℕ) :
    reading p P G 2 j = T p (z p 2 j) := by
  obtain ⟨hb,hn⟩ := large_z hp (by decide : 1 ≤ 2) j
  have h := bound hp s
  have hu : IsUnit (4:R p) := by
    rw [show (4:R p)=2*2 by norm_num]
    exact (u2 hp).mul (u2 hp)
  unfold reading
  rw [three hp (by decide : 1 ≤ 2) (by decide) rfl hn hb,no_correction hp,
    coeff_eq_zero_of_natDegree_lt (p:=X*P) (n:=2+2*(p-1)) (by omega),
    coeff_eq_zero_of_natDegree_lt (p:=X*P) (n:=2+(p-1)) (by omega),
    coeff_X_mul P 1,
    van_product hu (two_digit hp j) (s.eq 1 (by omega))]
  ring

end Elastic.Stirling.Short.Digits
