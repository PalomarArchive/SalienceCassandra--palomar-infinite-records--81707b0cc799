module

public import RowsScale

@[expose] public section

namespace Elastic.Stirling.Short.Rows

lemma above_diagonal_pos {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    0 < Nat.stirlingSecond n k := by
  induction n, hn using Nat.le_induction with
  | base => rw [Nat.stirlingSecond_self];decide
  | succ n hn ih =>
    rw [Nat.stirlingSecond_succ_left n k (by omega)]
    exact Nat.add_pos_left (Nat.mul_pos (by omega) ih) _

lemma later {k n m : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (hm : n < m) :
    Nat.stirlingSecond n k < Nat.stirlingSecond m k := by
  have go (i : ℕ) (hi : k ≤ i) : Nat.stirlingSecond i k < Nat.stirlingSecond (i+1) k := by
    rw [Nat.stirlingSecond_succ_left i k (by omega)]
    have := above_diagonal_pos hk hi
    nlinarith
  induction m,hm using Nat.le_induction with
  | base => exact go n hn
  | succ m hm ih => exact lt_trans ih (go m (by omega))

theorem raw_lt {p : ℕ} (hp : 5 ≤ p) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (_hb : b < p) (j : ℕ) :
    Nat.stirlingSecond ((a+(p-1)*j)*p^3+column p-1) (column p) <
    Nat.stirlingSecond ((b+(p-1)*j)*p^3+column p-1) (column p) := by
  have hl := (location hp).1
  have ht := Nat.le_self_pow (by decide : 4 ≠ 0) p
  have hs : 0 < (a+(p-1)*j)*p^3 := by positivity
  have hm := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab ((p-1)*j)) (by positivity : 0 < p^3)
  exact later (by omega) (by omega) (by omega)

variable {p : ℕ} [Fact p.Prime]

theorem shifted_two (hp : 5 ≤ p) {a b : ℕ} (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) (i r : ℕ) :
    (∀ j, record p a (i+j) = record p b (r+j)) ↔
      record p a i = record p b r ∧ record p a (i+1) = record p b (r+1) := by
  constructor
  · intro h;exact ⟨h 0,h 1⟩
  · rintro ⟨e,d⟩ j
    rw [compare_turns hp ha ha' hb hb'] at e d ⊢
    simp only [Nat.cast_add,Nat.cast_one] at d ⊢
    linear_combination (j:ZMod p)*d + (1-(j:ZMod p))*e

theorem shifted_iff (hp : 5 ≤ p) {a b : ℕ} (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) (i r : ℕ) :
    (∀ j, record p a (i+j) = record p b (r+j)) ↔
      record p a = record p b ∧ (record p a = 0 ∨ i ≡ r [MOD p]) := by
  rw [shifted_two hp ha ha' hb hb', whole hp ha ha' hb hb',silence hp ha ha',
      ← slope_ne_zero hp ha ha',ne_eq,not_not,← ZMod.natCast_eq_natCast_iff,
      compare_turns hp ha ha' hb hb',compare_turns hp ha ha' hb hb']
  simp only [Nat.cast_add,Nat.cast_one]
  constructor
  · rintro ⟨e,d⟩
    have v : slope p a = slope p b := by linear_combination d - e
    rw [← v,mul_eq_mul_left_iff,add_right_inj] at e
    exact ⟨v,e.symm⟩
  · rintro ⟨v,h⟩
    rw [← v]
    rcases h with h|h <;> simp [h]

end Elastic.Stirling.Short.Rows
