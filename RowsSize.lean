module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Elastic.Stirling.Short.Rows
open Finset

/-- In each interval of length H+1, all but the last point start
    a short gap. This estimate works with any list of gap budgets. -/
theorem gap_budget {p H : ℕ} (S : Finset ℕ) (hs : ∀ x ∈ S, x < p)
    (g : ℕ → ℕ) (hg : ∀ h : ℕ, 1 ≤ h → h ≤ H →
      (S.filter (fun x => x+h ∈ S)).card ≤ g h) :
    S.card ≤ (p-1)/(H+1)+1 + ∑ i ∈ range H, g (i+1) := by
  let F (i : ℕ) := S.filter (fun x => x+(i+1) ∈ S)
  let U := (range H).biUnion F
  let T := S \ U
  have short (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T)
      (he : x/(H+1) = y/(H+1)) : y ≤ x := by
    by_contra! h
    obtain ⟨hxs,hxu⟩ := mem_sdiff.mp hx
    have hys := (mem_sdiff.mp hy).1
    have e := Nat.lt_div_mul_add (a:=y) (Nat.succ_pos H)
    rw [Nat.succ_eq_add_one,← he] at e
    have d := Nat.div_mul_le_self x (H+1)
    apply hxu
    refine mem_biUnion.mpr ⟨y-x-1,mem_range.mpr (by omega),?_⟩
    exact mem_filter.mpr ⟨hxs, by rw [show x+(y-x-1+1)=y by omega];exact hys⟩
  have ht : T.card ≤ (p-1)/(H+1)+1 := by
    rw [←card_range ((p-1)/(H+1)+1)]
    apply card_le_card_of_injOn (fun x => x/(H+1))
    · intro x hx
      have h := hs x (mem_sdiff.mp hx).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro x hx y hy he
      exact le_antisymm (short y hy x hx he.symm) (short x hx y hy he)
  have hu : U.card ≤ ∑ i ∈ range H, g (i+1) := by
    refine le_trans card_biUnion_le (sum_le_sum (fun i hi => ?_))
    exact hg (i+1) (by omega) (mem_range.mp hi)
  have sub : S ⊆ T ∪ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact le_trans (card_le_card sub) (le_trans (card_union_le _ _) (Nat.add_le_add ht hu))

theorem class_bound_sharp {p H : ℕ} (S : Finset ℕ) (hs : ∀ x ∈ S, x < p)
    (hg : ∀ h : ℕ, 1 ≤ h → h < p → (S.filter (fun x => x+h ∈ S)).card ≤ h+1)
    (hHp : H < p) : S.card ≤ (p-1)/(H+1)+1 + H*(H+3)/2 := by
  have h := gap_budget (H:=H) S hs (fun h => h+1)
    (fun t ht ht' => hg t ht (by omega))
  have he : (∑ i ∈ range H, (i+1+1)) = H*(H+3)/2 := by
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_one]
    have e := sum_range_id_mul_two H
    have f : H*(H-1)+H=H*H := by
      cases H with
      | zero => decide
      | succ n => rw [Nat.succ_sub_one];ring
    have hh : H*(H+3)= (∑ i ∈ range H, i)*2 + H*4 := by
      rw [e];nlinarith only [f]
    omega
  rw [←he]
  exact h

theorem class_bound {p H : ℕ} (S : Finset ℕ) (hs : ∀ x ∈ S, x < p)
    (hg : ∀ h : ℕ, 1 ≤ h → h < p → (S.filter (fun x => x+h ∈ S)).card ≤ h+1)
    (hH : 1 ≤ H) (hHp : H < p) :
    S.card ≤ (p/H+1) + H*(H+3)/2 := by
  have e : (p-1)/(H+1) ≤ p/H :=
    (Nat.div_le_div_right (Nat.sub_le p 1)).trans (Nat.div_le_div_left (by omega) hH)
  exact (class_bound_sharp S hs hg hHp).trans (Nat.add_le_add_right (Nat.add_le_add_right e 1) _)

theorem class_cube {p H : ℕ} (S : Finset ℕ) (hs : ∀ x ∈ S, x < p)
    (hg : ∀ h : ℕ, 1 ≤ h → h < p → (S.filter (fun x => x+h ∈ S)).card ≤ h+1)
    (hH : 1 ≤ H) (hHp : H ≤ p) (h3 : p ≤ H^3) :
    2*S.card + 2 ≤ 3*H^2+H := by
  have b := class_bound_sharp S hs hg (H:=H-1) (by omega)
  rw [Nat.sub_add_cancel hH] at b
  have lt : (p-1)/H < H^2 := by
    rw [Nat.div_lt_iff_lt_mul hH,←pow_succ,show 2+1=(3:ℕ) by decide]
    omega
  have he : (H-1)*(H-1+3)+2=H^2+H := by
    cases H with
    | zero => omega
    | succ n => rw [Nat.succ_sub_one];ring
  omega


/-- Bound the number of source positions in terms of distinct observed values. -/
theorem image_cube {α : Type*} [DecidableEq α] {p H : ℕ}
    (S : Finset ℕ) (f : ℕ → α) (hs : ∀ x ∈ S, x < p)
    (hg : ∀ y : α, ∀ h : ℕ, 1 ≤ h → h < p →
      ((S.filter fun x => f x = y).filter (fun x => x+h ∈ S.filter (fun z => f z = y))).card ≤ h+1)
    (hH : 1 ≤ H) (hHp : H ≤ p) (h3 : p ≤ H^3) :
    S.card ≤ (3*H^2+H-2)/2 * (S.image f).card := by
  apply card_le_mul_card_image
  intro y _
  have b := class_cube (S.filter fun x => f x = y)
    (fun x hx => hs x (mem_filter.mp hx).1) (hg y) hH hHp h3
  omega

end Elastic.Stirling.Short.Rows
