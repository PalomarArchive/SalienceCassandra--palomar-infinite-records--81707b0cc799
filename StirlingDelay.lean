module

public import StirlingFamily

@[expose] public section

namespace Elastic.Stirling.Short
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma location (hp : 5 ≤ p) : p^4 < column p ∧ column p < 2*p^4 := by
  have he : column p + p^2 + p = p^4 + p^3*c p + 1 := by
    unfold column
    rw [show p*length p+1+p^2+p=p*(length p+1+p)+1 by ring,length_eq hp]
    ring
  have h₁ : p^3 ≤ p^3*c p := Nat.le_mul_of_pos_right _ (by unfold c;omega)
  have h₂ : p^3*c p < p^4 := by
    rw [pow_succ p 3]
    exact Nat.mul_lt_mul_of_pos_left (by unfold c;omega) (by positivity)
  have h₃ : p^2+p ≤ p^3 := by
    calc
      _ ≤ p^2+p^2 := Nat.add_le_add_left (Nat.le_self_pow (by decide) p) _
      _ ≤ _ := by rw [← two_mul, pow_succ' p 2]; exact Nat.mul_le_mul_right _ (by omega)
  omega

end Elastic.Stirling.Short
