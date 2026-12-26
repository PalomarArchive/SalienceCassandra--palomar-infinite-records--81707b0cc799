module

public import RowsScale

@[expose] public section

namespace Elastic.Stirling.Short.Rows

def rot (p t r : ℕ) : ℕ := if t + r < p then t+r else t+r-(p-1)

variable {p : ℕ}

lemma rot_valid (hp : 5 ≤ p) {t r : ℕ} (ht : 1 ≤ t) (hu : t < p) (hr : r < p-1) :
    1 ≤ rot p t r ∧ rot p t r < p := by
  unfold rot
  split <;> omega

lemma rot_inj (hp : 5 ≤ p) {a b r : ℕ} (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) (_hr : r < p-1) (h : rot p a r = rot p b r) :
    a = b := by
  unfold rot at h
  split_ifs at h <;> omega

variable [Fact p.Prime]

theorem coverage_iff (hp : 5 ≤ p) {r : ℕ} (hr : r < p-1) :
    (∀ t, 1 ≤ t → t < p → live p t ∨ live p (rot p t r)) ↔ r = (p-1)/2 := by
  have h := Digits.hc hp
  unfold live rot
  constructor
  · intro cover
    have e := cover 1 (by decide) (by omega)
    split at e
    · have d := cover (p-r) (by omega) (by omega)
      split at d <;> omega
    · omega
  · intro half t ht hu
    split <;> omega

theorem blind_unique_iff (hp : 5 ≤ p) {r : ℕ} (hr : r < p-1) :
    (∀ a b, 1 ≤ a → a < p → 1 ≤ b → b < p →
      ¬live p a → ¬live p (rot p a r) → ¬live p b → ¬live p (rot p b r) → a = b) ↔
      (p-1)/2 ≤ r+1 ∧ r ≤ (p-1)/2+1 := by
  have h := Digits.hc hp
  unfold live rot
  constructor
  · intro uniq
    constructor
    · by_contra bad
      by_cases rz : r = 0
      · have d := uniq 1 (p-1) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by split <;> omega) (by omega) (by split <;> omega)
        omega
      · have d := uniq (p-r) (p-r-1) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by split <;> omega) (by omega) (by split <;> omega)
        omega
    · by_contra bad
      have d := uniq 1 (p-1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by split <;> omega) (by omega) (by split <;> omega)
      omega
  · intro bound a b ha ha' hb hb' na ra nb rb
    split_ifs at ra rb <;> omega

end Elastic.Stirling.Short.Rows
