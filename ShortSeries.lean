module

public import StirlingShift
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

namespace Elastic.Stirling.Short
open Finset PowerSeries
noncomputable section

/-- Coefficients of (1 - X^(p-1))^(-(M+1)) modulo the third power. -/
def kernel (p M b : ℕ) : ZMod (p^3) :=
  if (p-1) ∣ b then ↑(Nat.choose (M + b/(p-1)) M) else 0

section StirlingSeries
variable {R : Type} [CommRing R]

/-- Index zero starts with S(k,k) = 1. The column A is recovered by multiplying by X. -/
def stirlingSeries (k : ℕ) : R⟦X⟧ := mk fun n => (Nat.stirlingSecond (n+k) k : R)

def denominator (k : ℕ) : Polynomial R :=
  ∏ i ∈ range k, (1 - Polynomial.C (↑(i+1 : ℕ) : R)*Polynomial.X)

lemma column_zero : stirlingSeries 0 = (1 : R⟦X⟧) := by
  ext n
  cases n with
  | zero => simp [stirlingSeries]
  | succ n => simp [stirlingSeries,Nat.stirlingSecond_succ_zero]

lemma column_step (k : ℕ) :
    (1 - C (↑(k+1 : ℕ) : R)*X) * stirlingSeries (k+1) = stirlingSeries k := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero =>
    simp only [map_sub, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero,
      stirlingSeries, coeff_mk, zero_add, Nat.stirlingSecond_self]
  | succ n =>
    rw [map_sub, coeff_C_mul, coeff_succ_X_mul]
    simp only [stirlingSeries, coeff_mk, Nat.succ_add, Nat.add_succ,
      Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul]
    ring

theorem denominator_column (k : ℕ) :
    (denominator (R:=R) k : R⟦X⟧) * stirlingSeries k = 1 := by
  induction k with
  | zero => simp [denominator, column_zero]
  | succ k ih =>
    have step : denominator (R:=R) (k+1) = denominator k *
        (1 - Polynomial.C (↑(k+1 : ℕ) : R)*Polynomial.X) := prod_range_succ _ _
    rw [step, Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_one,
      Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,mul_assoc,column_step,ih]

theorem column_A (k : ℕ) {n : ℕ} (hn : 0 < n) :
    coeff n (X * stirlingSeries k) = (A k n : R) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [coeff_succ_X_mul, stirlingSeries, coeff_mk, A, show t.succ + k - 1 = t + k by omega]
  simp

/-- In any commutative ring the first-order correction is exact if e² = 0.
The supplied inverses are only for the two ordinary powers of D. -/
lemma first_order (B W P D G e K L Y : R) (M : ℕ) (hW : B * W = 1)
    (hP : B * P = D^(M+1) + e * D^M * G) (he : e^2 = 0)
    (hK : K * D^(M+1) = 1) (hL : L * D^(M+2) = 1) :
    Y*W = (Y*P)*K - e * ((Y*P*G)*L) := by
  have hk : K = D*L := by
    calc
      K = K * (L * D^(M+2)) := by rw [hL, mul_one]
      _ = K * D^(M+1) * (D*L) := by ring
      _ = D*L := by rw [hK,one_mul]
  have hc : B*P*(D-e*G) = D^(M+2) := by
    rw [hP]
    calc
      _ = D^(M+2) - e^2 * D^M * G^2 := by ring
      _ = D^(M+2) := by rw [he, zero_mul,zero_mul,sub_zero]
  calc
    Y*W = Y * W * (L * D^(M+2)) := by rw [hL, mul_one]
    _ = Y * W * (L * (B*P*(D-e*G))) := by rw [hc]
    _ = (B*W) * (Y*P*(D*L) - e*((Y*P*G)*L)) := by ring
    _ = _ := by rw [hW,one_mul,hk]

end StirlingSeries

variable {p : ℕ}

def kernelSeries (p M : ℕ) : (ZMod (p^3))⟦X⟧ := mk (kernel p M)

lemma kernel_inverse (hp : 1 < p) (M : ℕ) :
    kernelSeries p M * (1-X^(p-1))^(M+1) = 1 := by
  have h : p-1 ≠ 0 := by omega
  have he : kernelSeries p M = expand (p-1) h
      (mk fun n => (Nat.choose (M+n) M : ZMod (p^3))) := by
    ext n
    simp only [kernelSeries,coeff_mk,kernel,coeff_expand]
  have hh := congrArg (expand (p-1) h) (mk_add_choose_mul_one_sub_pow_eq_one (ZMod (p^3)) M)
  rw [he]
  simpa only [map_mul,map_pow,map_sub,map_one,expand_X] using hh

lemma truncated_kernel {n : ℕ} (hn : 2*p ≤ n)
    (P : Polynomial (ZMod (p^3))) (hP : P.natDegree ≤ 2*p) (M : ℕ) :
    coeff n ((P : (ZMod (p^3))⟦X⟧) * kernelSeries p M) =
      ∑ i ∈ range (2*p+1), P.coeff i * kernel p M (n-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe,kernelSeries,coeff_mk]
  symm
  apply sum_subset (range_mono (show 2*p+1 ≤ n.succ by omega))
  intro i _ hi
  rw [mem_range] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega),zero_mul]

lemma nilpotent_digit (p : ℕ) :
    (C ((p : ZMod (p^3))^2))^2 = 0 := by
  rw [← map_pow,← pow_mul,show 2*2 = 3+1 by decide,pow_succ _ 3,← Nat.cast_pow,
    ZMod.natCast_self, zero_mul,map_zero]


/-- Transfer an exact perturbed denominator at precision p³ to two short
binomial sums. The power-series identity works even when k ≠ p*M+1. -/
theorem third_digit_general {M k n : ℕ} (hp : 1 < p) (hn : 2*p ≤ n)
    (P G : Polynomial (ZMod (p^3)))
    (hpoly : denominator k * P = (1 - Polynomial.X^(p-1))^(M+1) +
      Polynomial.C (↑(p^2:ℕ) : ZMod (p^3)) * (1 - Polynomial.X^(p-1))^M * G)
    (h₁ : (Polynomial.X*P).natDegree ≤ 2*p) (h₂ : (Polynomial.X*P*G).natDegree ≤ 2*p) :
    (A k n : ZMod (p^3)) =
    (∑ i ∈ range (2*p+1), (Polynomial.X*P).coeff i * kernel p M (n-i)) -
      (p : ZMod (p^3))^2 *
      (∑ i ∈ range (2*p+1), (Polynomial.X*P*G).coeff i * kernel p (M+1) (n-i)) := by
  have h := congrArg Polynomial.toPowerSeries hpoly
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C, Nat.cast_pow] at h
  have eq := first_order _ _ _ _ _ _ _ _ X M (denominator_column k)
    h (nilpotent_digit p) (kernel_inverse hp M) (kernel_inverse hp (M+1))
  rw [← column_A k (show 0 < n by omega),eq,map_sub,coeff_C_mul,
    ← truncated_kernel hn _ h₁,← truncated_kernel hn _ h₂]
  simp only [Polynomial.coe_mul,Polynomial.coe_X]

open Polynomial in
theorem third_digit {p M k n : ℕ} (hp : Nat.Prime p) (hk : k = p*M+1) (hn : 2*p ≤ n)
    (P G : Polynomial (ZMod (p^3)))
    (hpoly : (∏ i ∈ Finset.range k,
      (1 - Polynomial.C (↑(i+1:ℕ):ZMod (p^3))*Polynomial.X))*P =
      (1-Polynomial.X^(p-1))^(M+1) + Polynomial.C (↑(p^2:ℕ):ZMod (p^3))*
      (1-Polynomial.X^(p-1))^M*G)
    (h₁ : (Polynomial.X*P).natDegree ≤ 2*p) (h₂ : (Polynomial.X*P*G).natDegree ≤ 2*p) :
    (A k n : ZMod (p^3)) =
    (∑ i ∈ Finset.range (2*p+1), (Polynomial.X*P).coeff i * kernel p M (n-i)) -
      (p:ZMod (p^3))^2 *
      (∑ i ∈ Finset.range (2*p+1), (Polynomial.X*P*G).coeff i * kernel p (M+1) (n-i)) := by
  subst k
  exact third_digit_general hp.one_lt hn P G hpoly h₁ h₂

end
end Elastic.Stirling.Short
