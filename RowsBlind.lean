module

public import RowsRotation

@[expose] public section

namespace Elastic.Stirling.Short.Rows
open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem blind_count (hp : 5 ≤ p) {r : ℕ} (hr : r < p-1) :
    ((Icc 1 (p-1)).filter (fun t => ¬live p t ∧ ¬live p (rot p t r))).card =
      ((p-1)/2 - r) + (r - (p-1)/2) := by
  let N := (p-1)/2
  let S := (Icc 1 (p-1)).filter (fun t => ¬live p t ∧ ¬live p (rot p t r))
  change S.card = (N-r) + (r-N)
  have h := Digits.hc hp
  by_cases rz : r = 0
  · have e : S = insert 1 (Icc (N+2) (p-1)) := by
      ext t
      unfold S
      rw [Finset.mem_filter]
      simp only [mem_Icc,live,rot,mem_insert]
      split <;> omega
    rw [e,card_insert_of_notMem (by rw [mem_Icc];omega),Nat.card_Icc]
    omega
  by_cases rs : r ≤ N
  · have e : S = Icc (N+2) (p-r) := by
      ext t
      unfold S
      rw [Finset.mem_filter]
      simp only [mem_Icc,live,rot]
      split <;> omega
    rw [e,Nat.card_Icc]
    omega
  · have e : S = insert 1 (Icc (3*N+2-r) (p-1)) := by
      ext t
      unfold S
      rw [Finset.mem_filter]
      simp only [mem_Icc,live,rot,mem_insert]
      split <;> omega
    rw [e,card_insert_of_notMem (by rw [mem_Icc];omega),Nat.card_Icc]
    omega

end Elastic.Stirling.Short.Rows
