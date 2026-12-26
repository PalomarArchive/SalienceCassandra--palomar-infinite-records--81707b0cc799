module

public import StirlingLists
public import StirlingLift

@[expose] public section

namespace Elastic.Stirling.Lists
open Finset Polynomial
noncomputable section

/-- Apply the operator E³−E repeatedly to the entire Stirling family. -/
def step : ℕ → ℕ → ℕ → ℤ
  | 0 => S
  | i+1 => fun k n => step i k (n+3) - step i k (n+1)

lemma step_family (d : ℕ) : Family (step d) := by
  induction d with
  | zero => exact stir_family
  | succ d ih => exact reduce_family ih 3 1

/-- A block of three roots is lost at each step modulo 3.
    Each additional step buys an additional digit. -/
theorem step_dvd (d R k : ℕ) (h : k + 3*R ≤ 3*(d+1)) (n : ℕ) :
    (3:ℤ)^R ∣ step d k n := by
  induction d generalizing R k n with
  | zero =>
    by_cases hr : R = 0
    · simp [hr]
    rw [show k = 0 by omega,(step_family 0).1]
    exact dvd_zero _
  | succ d ih =>
    by_cases hk : k = 0
    · rw [hk,(step_family (d+1)).1]
      exact dvd_zero _
    cases R with
    | zero => simp
    | succ r =>
      obtain ⟨g,hg,he⟩ := extract (step_family d) (3^r) k
        (fun i hi => ih r i (by omega) 0)
      have hs : (3:ℤ)^(r+1) ∣ step d (k-3) n := by
        by_cases hh : 3 ≤ k
        · exact ih (r+1) (k-3) (by omega) n
        rw [show k-3=0 by omega,(step_family d).1]
        exact dvd_zero _
      have hh : (3:ℤ) ∣ g k (n+3)-g k (n+1)-g (k-3) n :=
        drop_div (p:=3) hg 0 k n
      rw [step]
      dsimp only
      rw [he k le_rfl,he k le_rfl,pow_succ]
      rw [he (k-3) (by omega),pow_succ] at hs
      convert dvd_add (mul_dvd_mul_left ((3:ℤ)^r) hh) hs using 1
      ring

lemma step_diff (d k b v : ℕ) (h : d ≤ b) :
    diff d (fun t => S k (b+2*t)) v = step d k (b+2*v-d) := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    rw [diff,ih _ (by omega),ih _ (by omega),step]
    congr 2 <;> omega

lemma parity_dvd (d R k : ℕ) (h : k + 3*R ≤ 3*(d+1)) (hk : d+2 ≤ k) (u v : ℕ) :
    (3:ℤ)^R ∣ diff d (fun t => A k (u+2*t)) v := by
  have ha : (fun t => A k (u+2*t)) = (fun t => S k (u+k-2+2*t)) := by
    funext t
    unfold A S
    congr 2
    omega
  rw [ha,step_diff d k (u+k-2) v (by omega)]
  apply step_dvd _ _ _ h

lemma compress_zero {d : ℕ} (hd : 0 < d) (w : ℕ → ℤ) (u v : ℕ) :
    diff d (fun t => compressed d w (u+2*t)) v = 0 := by
  have he : (fun t => compressed d w (u+2*t)) = fun t =>
      ∑ j ∈ (range (2*d)).filter (fun j => j%2=u%2),
        w j * ((((2*(d-1)+u-j)/2+1*t).choose (d-1)):ℤ) := by
    funext t
    unfold compressed
    rw [show (u+2*t)%2=u%2 by omega]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have hp := (mem_filter.mp hj).2
    rw [show (2*(d-1)+(u+2*t)-j)/2=(2*(d-1)+u-j)/2+1*t by omega]
  rw [he,diff_sum (f:=fun j t => ((((2*(d-1)+u-j)/2+1*t).choose (d-1)):ℤ))]
  apply sum_eq_zero
  intro j _
  rw [diff_choose,pow_one,add_sub_cancel_left,coeff_mul_X_pow']
  simp [show ¬ d ≤ d-1 by omega]

lemma partial_numerator (d b : ℕ) (h : b ≤ 2*d) (f : ℕ → ℤ) :
    ∃ w, ∀ n < b, compressed d w n = f n := by
  induction b with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | succ b ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    let w' : ℕ → ℤ := fun j => if j=b then f b - compressed d w b else 0
    refine ⟨fun j => w j + w' j, ?_⟩
    intro n hn
    have split : compressed d (fun j => w j + w' j) n =
        compressed d w n + compressed d w' n := by
      unfold compressed
      simp only [add_mul, sum_add_distrib]
    rw [split]
    have one : compressed d w' n =
        if b%2=n%2 then w' b * ((((2*(d-1)+n-b)/2).choose (d-1)):ℤ) else 0 := by
      unfold compressed
      split
      · next ht =>
        rw [sum_eq_single_of_mem b (mem_filter.mpr ⟨mem_range.mpr (by omega),ht⟩)]
        intro j _ hj
        simp [w',hj]
      · next ht =>
        apply sum_eq_zero
        intro j hj
        have hne : j ≠ b := by rintro rfl;exact ht (mem_filter.mp hj).2
        simp [w',hne]
    rw [one]
    by_cases eq : n=b
    · subst n
      simp only [↓reduceIte]
      rw [show (2*(d-1)+b-b)/2 = d-1 by omega,Nat.choose_self]
      simp [w']
    rw [hw n (by omega)]
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega : (2*(d-1)+n-b)/2 < d-1)]
      simp
    · simp

lemma extend_numerator {d R k : ℕ} (hd : 0 < d) (h : k + 3*R ≤ 3*(d+1))
    (hk : d+2 ≤ k) (w : ℕ → ℤ) (b : ℕ)
    (ht : ∀ n ≥ b, n < b+2*d → A k n ≡ compressed d w n [ZMOD (3:ℤ)^R]) :
    ∀ n ≥ b, A k n ≡ compressed d w n [ZMOD (3:ℤ)^R] := by
  intro n hn
  obtain ⟨u,v,hu,hu',rfl⟩ : ∃ u v : ℕ, b ≤ u ∧ u < b+2 ∧ n = u+2*v :=
    ⟨b+(n-b)%2,(n-b)/2,by omega,by omega,by omega⟩
  apply Int.modEq_iff_dvd.mpr
  apply forward (b:=d) (f:=fun t => compressed d w (u+2*t) - A k (u+2*t)) _ _ v
  · intro t
    rw [diff_sub,compress_zero hd]
    exact dvd_sub (dvd_zero _) (parity_dvd d R k h hk u t)
  · intro t ht'
    exact (ht _ (by omega) (by omega)).dvd

theorem check_numerator {d R k : ℕ} (hd : 0 < d) (h : k+3*R ≤ 3*(d+1))
    (hk : d+2 ≤ k) (w : ℕ → ℤ)
    (ht : ∀ n > 0, n ≤ 2*d → A k n ≡ compressed d w n [ZMOD (3:ℤ)^R]) :
    ∀ n > 0, A k n ≡ compressed d w n [ZMOD (3:ℤ)^R] :=
  extend_numerator hd h hk w 1 (fun n hn hi => ht n hn (by omega))

theorem has_numerator {d R k : ℕ} (hd : 0 < d) (h : k + 3*R ≤ 3*(d+1))
    (hk : d+2 ≤ k) :
    ∃ w, ∀ n, A k n ≡ compressed d w n [ZMOD (3:ℤ)^R] := by
  obtain ⟨w,hw⟩ := partial_numerator d (2*d) le_rfl (A k)
  have h0 : ∀ n ≥ 0, n < 0+2*d → A k n ≡ compressed d w n [ZMOD (3:ℤ)^R] :=
    fun n _ hn => by rw [hw n (by omega)]
  exact ⟨w,fun n => extend_numerator hd h hk w 0 h0 n (Nat.zero_le _)⟩

theorem stirling_two_lists {d R k s a : ℕ} (hd : 0 < d) (h : k + 3*R ≤ 3*(d+1))
    (hk : d+2 ≤ k) (hs : s ≤ R) :
    (∀ m > 0, (3:ℤ)^s ∣ A k (3^(a+1)*m) - A k (3^a*m)) ↔
    (∀ m > 0, m ≤ 2*width d a s → (3:ℤ)^s ∣ A k (3^(a+1)*m) - A k (3^a*m)) := by
  obtain ⟨w,hw⟩ := has_numerator hd h hk
  exact two_lists hd hs w (fun n _ => hw n)

end
end Elastic.Stirling.Lists
