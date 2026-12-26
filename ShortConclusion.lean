module

public import ShortSampling
public import ShortSeries
public import ShortBlocks
public import ShortTail

@[expose] public section

namespace Elastic.Stirling.Short
open Polynomial Digits
variable {p : ℕ} [Fact p.Prime]

theorem complete_samples (hp : 5 ≤ p) :
    ∃ P G : (R p)[X], Setup p P G ∧ ∀ t j : ℕ, 1 ≤ t →
    (A (column p) (t+(p-1)*z p t j) : R p) = reading p P G t j := by
  have hk : column p + (p-1) = p^2*H p := by
    rw [column,pow_two,mul_assoc,← hlen hp,Nat.mul_succ]
    omega
  obtain ⟨P,he,hd,hl,ht⟩ := short_tail hp hk
  obtain ⟨G,hb,hg,hf⟩ := den_blocks hp (H p)
  have hs : Setup p P G := ⟨hd,hl,ht,hb,hf⟩
  refine ⟨P,G,hs,?_⟩
  intro t j hot
  have hden : den p (column p)*P = (1-X^(p-1))^(length p+1) +
      C (↑(p^2:ℕ):R p)*(1-X^(p-1))^(length p)*G := by
    change den p (column p)*P = den p (p^2*H p) at he
    rw [he,show p^2*H p=p*(p*H p) by ring,hg,←hlen hp,Nat.add_sub_cancel,Nat.cast_pow]
  have h := Digits.bound hp hs
  have hh := natDegree_mul_le_of_le h hb
  exact third_digit (Fact.out : p.Prime) (k:=column p) (M:=length p) rfl
    (large_z hp hot j).2 P G hden (by omega) (by omega)

omit [Fact p.Prime] in
lemma sample_index (hp : 5 ≤ p) (t j : ℕ) :
    t+(p-1)*z p t j = t*p^3 + (p-1)*p^3*j := by
  have h : p-1+1=p := by omega
  unfold z
  linear_combination (norm := ring) (t+p*t+p^2*t)*h

end Elastic.Stirling.Short
