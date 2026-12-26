module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Elastic.Stirling.Lists
open Finset Polynomial
noncomputable section
abbrev Poly := Polynomial ℤ

/-- Forward differences in the index, with values in the integers. -/
def diff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, n => f n
  | b+1, f, n => diff b f (n+1) - diff b f n

theorem forward {M : ℤ} {b : ℕ} {f : ℕ → ℤ}
    (hd : ∀ n, M ∣ diff b f n)
    (ht : ∀ n < b, M ∣ f n) : ∀ n, M ∣ f n := by
  induction b generalizing f with
  | zero => exact hd
  | succ b ih =>
    let g := fun n => f (n+1) - f n
    have hg (j n : ℕ) : diff j g n = diff (j+1) f n := by
      induction j generalizing n with
      | zero => rfl
      | succ j ij =>
        rw [diff,ij,ij]
        rfl
    have hs := ih (f:=g) (fun n => by rw [hg]; exact hd n)
      (fun n hn => dvd_sub (ht _ (by omega)) (ht _ (by omega)))
    intro n
    induction n with
    | zero => exact ht 0 (by omega)
    | succ n hn =>
      have hh := dvd_add (hs n) hn
      simpa only [g,sub_add_cancel] using hh

lemma diff_sum (b : ℕ) (S : Finset ℕ) (w : ℕ → ℤ) (f : ℕ → ℕ → ℤ) (v : ℕ) :
    diff b (fun n => ∑ t ∈ S, w t * f t n) v =
    ∑ t ∈ S, w t * diff b (f t) v := by
  induction b generalizing v with
  | zero => rfl
  | succ b ih =>
    rw [diff,ih,ih, ← sum_sub_distrib]
    exact sum_congr rfl (fun t _ => (mul_sub _ _ _).symm)

lemma diff_sub (b : ℕ) (f g : ℕ → ℤ) (v : ℕ) :
    diff b (fun n => f n - g n) v = diff b f v - diff b g v := by
  induction b generalizing v with
  | zero => rfl
  | succ b ih =>
    rw [diff,ih,ih,diff,diff]
    ring

lemma freshman (j : ℕ) :
    ∃ P : Poly, (1+X)^(3^j) - 1 = X^(3^j) + P*C 3 := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨P,hP⟩ := ih
    let T : Poly := X^(3^j)
    have hp : (1+X)^(3^j) = T + P * C 3 + 1 := sub_eq_iff_eq_add.mp hP
    refine ⟨(T+1)*T + (T+1)^2*P*3 + (T+1)*P^2*9 + P^3*9,?_⟩
    rw [pow_succ,pow_mul,pow_mul,hp]
    change (T + P * C 3 + 1)^3 - 1 = T^3 + _
    norm_num
    ring

lemma vanish {Q P : Poly} {q : ℕ} (hq : Q = X^q + P*C 3)
    (b s r : ℕ) (hb : s ≤ b) (hr : r < (b+1-s)*q) (R : Poly) :
    (3:ℤ)^s ∣ (R*Q^b).coeff r := by
  induction b generalizing s r R with
  | zero =>
    rw [show s = 0 by omega,pow_zero]
    exact one_dvd _
  | succ b ih =>
    cases s with
    | zero => simp
    | succ s =>
      have he : R*Q^(b+1) = R*Q^b*X^q + (R*P*Q^b)*C 3 := by
        rw [pow_succ,hq]
        ring
      rw [he,coeff_add,coeff_mul_X_pow',coeff_mul_C]
      apply dvd_add
      · split
        · next h =>
          have hb' : s+1 ≤ b := by
            by_contra! he'
            rw [show b+1+1-(s+1) = 1 by omega,one_mul] at hr
            omega
          apply ih _ _ hb' _ R
          rw [show b+1+1-(s+1) = (b+1-(s+1))+1 by omega,add_mul,one_mul] at hr
          omega
        · exact dvd_zero _
      · rw [pow_succ]
        exact mul_dvd_mul_right (ih s r (by omega)
          (by rw [show b+1-s=b+1+1-(s+1) by omega];exact hr) _) _

lemma diff_choose (b c q r v : ℕ) :
    diff b (fun n => ((c+q*n).choose r : ℤ)) v =
    (((1+X : Poly)^(c+q*v)) * ((1+X)^q - 1)^b).coeff r := by
  induction b generalizing v with
  | zero => simp [diff,coeff_one_add_X_pow]
  | succ b ih =>
    rw [diff,ih,ih,←coeff_sub,Nat.mul_add,mul_one,←add_assoc,pow_add _ (c+q*v),pow_succ]
    congr 1
    ring

theorem binomial_test (r c i b s : ℕ) (hb : s ≤ b) (hr : r < (b+1-s)*3^i) :
    ∀ v, (3:ℤ)^s ∣ diff b (fun n => ((c+3^i*n).choose r : ℤ)) v := by
  intro v
  obtain ⟨P,hP⟩ := freshman i
  rw [diff_choose]
  exact vanish hP b s r hb hr _

/-- Coefficient of the series with numerator w(t), 0 ≤ t < 2d,
    and denominator (1-x²)^d. The half-index is offset before subtraction. -/
def compressed (d : ℕ) (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ t ∈ (range (2*d)).filter (fun t => t%2 = n%2),
    w t * (((2*(d-1)+n-t)/2).choose (d-1) : ℤ)

lemma parity (i u v : ℕ) : (3^i*(u+2*v))%2 = u%2 := by
  rw [Nat.mul_mod,Nat.pow_mod]
  norm_num

lemma arithmetic {d u t : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u)
    (ht : t < 2*d) (i v : ℕ) :
    (2*(d-1)+3^i*(u+2*v)-t)/2 = (2*(d-1)+3^i*u-t)/2+3^i*v := by
  have hpos : 1 ≤ 3^i*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  rw [Nat.mul_add,←Nat.mul_assoc, Nat.mul_comm (3^i) 2, Nat.mul_assoc]
  omega

lemma compressed_parity {d u : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u) (i : ℕ) (w : ℕ → ℤ) :
    (fun v => compressed d w (3^i*(u+2*v))) = fun v =>
    ∑ t ∈ (range (2*d)).filter (fun t => t%2 = u%2),
      w t * (((2*(d-1)+3^i*u-t)/2+3^i*v).choose (d-1) : ℤ) := by
  funext v
  unfold compressed
  simp only [parity]
  refine sum_congr rfl fun t ht => ?_
  rw [arithmetic hd hu (mem_range.mp (mem_filter.mp ht).1)]

def width (d a s : ℕ) := (d-1) / 3^a + s

lemma compressed_diff {d u : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u) {a i : ℕ} (hi : a ≤ i)
    (s v : ℕ) (w : ℕ → ℤ) :
    (3:ℤ)^s ∣ diff (width d a s) (fun z => compressed d w (3^i*(u+2*z))) v := by
  rw [compressed_parity hd hu,diff_sum (f:=fun t z =>
    (((2*(d-1)+3^i*u-t)/2+3^i*z).choose (d-1) : ℤ))]
  apply Finset.dvd_sum
  intro t _
  apply dvd_mul_of_dvd_right
  apply binomial_test
  · exact Nat.le_add_left _ _
  · rw [show width d a s + 1 - s = (d-1)/3^a + 1 by unfold width;rw [Nat.add_right_comm,Nat.add_sub_cancel]]
    have hz : 0 < 3^a := Nat.pow_pos (by decide)
    have hh : d-1 < ((d-1)/3^a+1)*3^a := (Nat.div_lt_iff_lt_mul hz).mp (by omega)
    exact hh.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi))

lemma one_list {d a s u : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u) (w : ℕ → ℤ)
    (hfinite : ∀ v < width d a s, (3:ℤ)^s ∣
       compressed d w (3^(a+1)*(u+2*v)) - compressed d w (3^a*(u+2*v))) :
    ∀ v, (3:ℤ)^s ∣
       compressed d w (3^(a+1)*(u+2*v)) - compressed d w (3^a*(u+2*v)) := by
  apply forward (f:=fun v => compressed d w (3^(a+1)*(u+2*v)) -
    compressed d w (3^a*(u+2*v))) _ hfinite
  intro v
  rw [diff_sub]
  exact dvd_sub (compressed_diff hd hu (Nat.le_succ a) s v w)
    (compressed_diff hd hu (le_refl a) s v w)

/-- An exact finite test whenever the sequence has this compressed numerator
    modulo 3^R. Here a is the *lower* level of the two observations. -/
theorem two_lists {d a s R : ℕ} {A : ℕ → ℤ}
    (hd : 1 ≤ d) (hs : s ≤ R) (w : ℕ → ℤ)
    (hrep : ∀ n > 0, A n ≡ compressed d w n [ZMOD (3:ℤ)^R]) :
    (∀ m > 0, (3:ℤ)^s ∣ A (3^(a+1)*m) - A (3^a*m)) ↔
    (∀ m > 0, m ≤ 2*width d a s → (3:ℤ)^s ∣ A (3^(a+1)*m) - A (3^a*m)) := by
  refine ⟨fun h m hm _ => h m hm,?_⟩
  have hmod (i m : ℕ) (hm : 0 < m) :
      A (3^i*m) ≡ compressed d w (3^i*m) [ZMOD (3:ℤ)^s] :=
    Int.modEq_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ hs)
      (hrep _ (Nat.mul_pos (Nat.pow_pos (by decide)) hm)).dvd)
  have heq (m : ℕ) (hm : 0 < m) :=
    ((hmod (a+1) m hm).sub (hmod a m hm)).dvd_iff
  intro h m hm
  obtain ⟨u,v,hu,hu',rfl⟩ : ∃ u v : ℕ, 1 ≤ u ∧ u ≤ 2 ∧ m = u+2*v := by
    exact ⟨(m-1)%2+1,(m-1)/2,by omega,by omega,by omega⟩
  apply (heq _ hm).mpr
  apply one_list hd hu w _ v
  intro j hj
  exact (heq _ (by omega)).mp (h _ (by omega) (by omega))

end
end Elastic.Stirling.Lists
