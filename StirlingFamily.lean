module

public import StirlingShift

@[expose] public section

namespace Elastic.Stirling.Short
variable {p : ℕ} [Fact p.Prime]

def c (p : ℕ) := (p-3)/2
def length (p : ℕ) := p^3 + c p*p^2 - p - 1
def column (p : ℕ) := p*length p + 1

omit [Fact p.Prime] in
lemma length_eq (hp : 5 ≤ p) : length p + 1 + p = p^3+c p*p^2 := by
  have hb : p+1 ≤ p^3 := by nlinarith [show p^2 ≤ p^3 by exact Nat.pow_le_pow_right (by omega) (by omega)]
  unfold length;omega

end Elastic.Stirling.Short
