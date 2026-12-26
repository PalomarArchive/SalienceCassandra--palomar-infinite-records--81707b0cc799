module

public import StirlingShift
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Elastic.Stirling.Short.Center
open Finset
variable {R : Type} [CommRing R]

lemma prod3 (D P : R) (f : ℕ → R) (hf : ∀ j, P ∣ f j) (hp : P^3=0) (n : ℕ) :
    2 * (∏ j ∈ range n, (D+f j)) = 2*D^n +
    2*D^(n-1)*(∑ j ∈ range n, f j) +
    D^(n-2)*((∑ j ∈ range n, f j)^2 - ∑ j ∈ range n, (f j)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : n < 2
    · rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> simp [sum_range_succ,prod_range_succ] <;> ring
    have hs : P^2 ∣ (∑ j ∈ range n, f j)^2 - ∑ j ∈ range n, (f j)^2 :=
      dvd_sub (pow_dvd_pow_of_dvd (dvd_sum fun i _ => hf i) _)
        (dvd_sum fun i _ => pow_dvd_pow_of_dvd (hf i) _)
    have hz := mul_dvd_mul hs (hf n)
    rw [← pow_succ,hp,zero_dvd_iff] at hz
    rw [prod_range_succ,sum_range_succ,sum_range_succ,← mul_assoc,ih,
        show n+1-1=n by omega,show n+1-2=n-1 by omega]
    generalize he : n-2 = d
    rw [show n-1=d+1 by omega]
    rw [show n=d+2 by omega] at hz ⊢
    linear_combination D^d*hz

lemma first_moment (P H q : R) (n : ℕ) (hn : (n:R)=P*H)
    (hq : 2*q+1=P) (hp : P^3=0) (hu : IsUnit (2:R)) :
    P * (∑ j ∈ range n, ((j:R)-q)) = 0 := by
  have ht (m : ℕ) : 2*(∑ j ∈ range m, ((j:R)-q)) = m*((m:R)-1-2*q) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,mul_add,ih]
      push_cast
      ring
  apply hu.mul_right_inj.mp
  rw [mul_zero,mul_left_comm,ht,hn,show P*H-1-2*q=P*(H-1) by linear_combination -hq]
  linear_combination H*(H-1)*hp

lemma second_moment (P H q : R) (n : ℕ) (hn : (n:R)=P*H)
    (hp : P^3=0) (hu : IsUnit (6:R)) :
    P^2 * (∑ j ∈ range n, ((j:R)-q)^2) = 0 := by
  have ht (m : ℕ) : 6*(∑ j ∈ range m, ((j:R)-q)^2) =
      m*((m-1)*(2*(m:R)-1) - 6*q*(m-1)+6*q^2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,mul_add,ih]
      push_cast
      ring
  apply hu.mul_right_inj.mp
  rw [mul_zero,mul_left_comm,ht,hn,←mul_assoc,← mul_assoc,← pow_succ,hp,zero_mul,zero_mul]

lemma centered (D P H q B L Q : R) (n : ℕ) (hn : (n:R)=P*H)
    (hq : 2*q+1=P) (hp : P^3=0) (hu : IsUnit (2:R)) (hv : IsUnit (6:R)) :
    (∏ j ∈ range n, (D + P*B + (P*((j:R)-q))*L + (P*((j:R)-q))^2*Q)) =
      D^n + P^2*D^(n-1)*(H*B) := by
  let f (j : ℕ) := P*B + (P*((j:R)-q))*L + (P*((j:R)-q))^2*Q
  have hf (j : ℕ) : P ∣ f j := by
    refine ⟨B+((j:R)-q)*L+P*((j:R)-q)^2*Q,?_⟩
    unfold f
    ring
  have h1 := first_moment P H q n hn hq hp hu
  have h2 := second_moment P H q n hn hp hv
  have hs : ∑ j ∈ range n, f j = P^2*H*B := by
    simp only [f,mul_pow,sum_add_distrib,←sum_mul,←mul_sum,sum_const,card_range,
      nsmul_eq_mul,h1,h2,hn,zero_mul,add_zero]
    ring
  have hsq (j : ℕ) : (f j)^2 =
      P^2*B^2 + P*(P*((j:R)-q))*(2*B*L) + P^2*((j:R)-q)^2*L^2 := by
    unfold f
    linear_combination (2*Q*((j:R)-q)^2*(B+((j:R)-q)*L)+P*((j:R)-q)^4*Q^2)*hp
  have hq' : (∑ j ∈ range n, (f j)^2) = 0 := by
    simp only [hsq,sum_add_distrib,←sum_mul,←mul_sum,sum_const,card_range,
      nsmul_eq_mul,h1,h2,hn,mul_zero,zero_mul,add_zero]
    linear_combination H*B^2*hp
  have hh : (P^2*H*B)^2 = 0 := by linear_combination P*H^2*B^2*hp
  have h := prod3 D P f hf hp n
  rw [hs,hq',hh] at h
  apply hu.mul_right_inj.mp
  have hc (j : ℕ) : D + P*B + (P*((j:R)-q))*L + (P*((j:R)-q))^2*Q = D + f j :=
    by unfold f; ring
  simp only [hc]
  rw [h]
  ring

end Elastic.Stirling.Short.Center
