module

public import RowsRecovery
public import RowsCensus

@[expose] public section

namespace Elastic.Stirling.Short.Rows

theorem seven_blind {t : ℕ} (ht : 1 ≤ t) (hu : t < 7) :
    (blind 7 t 1 ↔ t=5 ∨ t=6) ∧ (blind 7 t 2 ↔ t=5) ∧ ¬blind 7 t 3 := by
  simp only [blind,live,rot,c]
  split_ifs <;> omega

theorem seven_probe (j : ℕ) :
    W 7 2 0 = 4 ∧ W 7 3 0 = 4 ∧ scaled 7 2 j = 5 ∧ scaled 7 3 j = 2 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [digit_formula (p:=7) (t:=2) (by decide) (by decide) (by decide),
      digit_formula (p:=7) (t:=3) (by decide) (by decide) (by decide),
      scale_formula (p:=7) (t:=2) (by decide) (by decide) (by decide),
      scale_formula (p:=7) (t:=3) (by decide) (by decide) (by decide)]
  decide +kernel

theorem class97 {t : ℕ} (ht : 1 ≤ t) (hu : t < 97) :
    record 97 2 = record 97 t ↔ t=2 ∨ t=13 ∨ t=18 ∨ t=22 ∨ t=39 := by
  let : Fact (Nat.Prime 97) := ⟨by decide +kernel⟩
  have hn : record 97 2 ≠ 0 := by
    rw [Ne,silence (p:=97) (t:=2) (by decide) (by decide) (by decide)]
    simp only [not_not,live,c]
    decide
  by_cases h : t = 1
  · subst t
    have z : record 97 1 = 0 :=
      (silence (p:=97) (t:=1) (by decide) (by decide) (by decide)).mpr (by simp [live])
    simp [z,hn]
  by_cases h₂ : t = 2
  · simp [h₂]
  have hl : 2 < t := by omega
  have hq : (record 97 2 = record 97 t ∧ record 97 2 ≠ 0) ↔ record 97 2 = record 97 t := and_iff_left hn
  rw [← hq,informative_pair (p:=97) (by decide) (by decide) hl hu,←fastGap_ok]
  by_cases hb : t ≤ 49
  · have cert97 : ∀ i : Fin 50, 2 < i.val → (97 ∣ fastGap 2 i.val ↔
        i.val = 13 ∨ i.val = 18 ∨ i.val = 22 ∨ i.val = 39) := by decide +kernel
    have e := cert97 ⟨t,by omega⟩ hl
    simp only [show 2*t ≤ 97+1 by omega,e,h₂]
    simp
  · omega

end Elastic.Stirling.Short.Rows
