module

public import StirlingShift
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Elastic.Stirling
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem drop_div {f : ℕ → ℕ → ℤ} (h : Family f) (a k n : ℕ) :
    (p:ℤ) ∣ f k (n+p^(a+1)) - f k (n+p^a) - f (k-p^(a+1)) n := by
  let g : ℕ → Stream p := fun k n => (f k n : ZMod p)
  have hg : Family g := by
    constructor
    · simp [g,h.1]
    · intro i j; simp [g,h.2]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr (shift_difference hg a k n)

lemma reduce_family {f : ℕ → ℕ → ℤ} (h : Family f) (d e : ℕ) :
    Family (fun k n => f k (n+d) - f k (n+e)) := by
  constructor
  · simp [h.1]
  · intro i n
    dsimp
    rw [Nat.succ_add,Nat.succ_add,h.2,h.2]; push_cast; ring

def iterate (init : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => fun k => if k = 0 then 0 else init k
  | n+1 => fun k => match k with
    | 0 => 0
    | i+1 => ↑(i+1:ℕ)*iterate init n (i+1) + iterate init n i

lemma extract {f : ℕ → ℕ → ℤ} (h : Family f) (u : ℤ) (K : ℕ)
    (hv : ∀ i ≤ K, u ∣ f i 0) :
    ∃ g : ℕ → ℕ → ℤ, Family g ∧ ∀ i ≤ K, ∀ n, f i n = u*g i n := by
  let g := fun i n => iterate (fun j => f j 0 / u) n i
  have hg : Family g := by
    constructor
    · intro n; cases n <;> simp [g,iterate]
    · intro i n; rfl
  refine ⟨g,hg,?_⟩
  intro i hi n
  induction n generalizing i with
  | zero =>
    by_cases hh : i = 0
    · simp [hh,h.1,hg.1]
    · simp [g,iterate,hh,Int.mul_ediv_cancel' (hv i hi)]
  | succ n ih =>
    cases i with
    | zero => simp [h.1,hg.1]
    | succ i => rw [h.2,hg.2,ih (i+1) hi,ih i (by omega)]; ring

lemma lift_once {f : ℕ → ℕ → ℤ} (h : Family f) (u : ℤ) (a K : ℕ) (hk : K ≤ p^(a+1))
    (hv : ∀ i ≤ K, ∀ n, u ∣ f i (n+p^(a+1)) - f i (n+p^a)) :
    ∀ i ≤ K, ∀ n, u*p ∣ f i (n+p^(a+2)) - f i (n+p^(a+1)) := by
  obtain ⟨g,hg,he⟩ := extract (reduce_family h (p^(a+1)) (p^a)) u K (fun i hi => hv i hi 0)
  intro i hi n
  let v := p^a
  let d := p^(a+1)-v
  have hp : p.Prime := Fact.out
  have hd : v+v ≤ p^(a+1) := by rw [pow_succ]; exact (two_mul v ▸ (Nat.mul_le_mul_right v hp.two_le)).trans_eq (Nat.mul_comm _ _)
  have hvd : v+d=p^(a+1) := by unfold d;omega
  have hv' : v ≤ d := by omega
  have hh (t : ℕ) : (p:ℤ) ∣ g i (n+d+t*d) - g i (n+d) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ha := drop_div (p:=p) hg a i (n+d+t*d-v)
      rw [Nat.sub_eq_zero_of_le (hi.trans hk),hg.1,sub_zero] at ha
      have e1 : n+d+t*d-v+p^a=n+d+t*d := by change _+v=_;omega
      have e2 : n+d+t*d-v+p^(a+1)=n+d+(t+1)*d := by rw [Nat.succ_mul];omega
      rw [e1,e2] at ha
      convert dvd_add ha ih using 1
      ring
  have total (t : ℕ) : u*p ∣ f i (n+p^(a+1)+t*d) - f i (n+p^(a+1)) -
      u * (t * g i (n+d)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hh' := mul_dvd_mul_left u (hh t)
      have eq := he i hi (n+d+t*d)
      rw [show n+d+t*d+p^(a+1)=n+p^(a+1)+(t+1)*d by rw [Nat.succ_mul];omega,
          show n+d+t*d+p^a=n+p^(a+1)+t*d by change _+v=_;omega] at eq
      convert dvd_add ih hh' using 1
      push_cast
      linear_combination eq
  have eq : p^(a+1)+p*d = p^(a+2) := by
    calc
      _ = p * (v+d) := by rw [mul_add,mul_comm p v]; unfold v; rw [← pow_succ]
      _ = _ := by rw [hvd,mul_comm,← pow_succ]
  have ht := total p
  rw [Nat.add_assoc n,eq,← mul_assoc] at ht
  exact (dvd_sub_left (dvd_mul_right (u*p) (g i (n+d)))).mp ht

end
end Elastic.Stirling
