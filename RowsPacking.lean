module

public import RowsSize
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace Elastic.Stirling.Short.Rows
open Finset

theorem packing_bound {α : Type*} [DecidableEq α] {p H N : ℕ}
    (S : Finset ℕ) (f : ℕ → α)
    (hs : ∀ x ∈ S, 2 ≤ x ∧ x ≤ N+1)
    (hg : ∀ h : ℕ, 1 ≤ h → h < p →
      (S.filter (fun x => x+h ∈ S ∧ f x = f (x+h))).card ≤ h+1)
    (hHp : H < p) :
    S.card ≤ (S.image f).card * ((N-1)/(H+1)+1) + H*(H+3)/2 := by
  let F (i : ℕ) := S.filter (fun x => x+(i+1) ∈ S ∧ f x = f (x+(i+1)))
  let U := (range H).biUnion F
  let T := S \ U
  let bucket (x : ℕ) := (x-2)/(H+1)
  have short (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T)
      (he : bucket x = bucket y) (hf : f x = f y) : y ≤ x := by
    by_contra! h
    obtain ⟨hxs,hxu⟩ := mem_sdiff.mp hx
    have hys := (mem_sdiff.mp hy).1
    have hx' := (hs _ hxs).1
    have e := Nat.lt_div_mul_add (a:=y-2) (Nat.succ_pos H)
    unfold bucket at he
    rw [Nat.succ_eq_add_one,←he] at e
    have d := Nat.div_mul_le_self (x-2) (H+1)
    apply hxu
    refine mem_biUnion.mpr ⟨y-x-1,mem_range.mpr (by omega),?_⟩
    refine mem_filter.mpr ⟨hxs,?_⟩
    rw [show x+(y-x-1+1)=y by omega]
    exact ⟨hys,hf⟩
  have ht : T.card ≤ (S.image f).card * ((N-1)/(H+1)+1) := by
    rw [←card_range ((N-1)/(H+1)+1),←card_product]
    apply card_le_card_of_injOn (fun x => (f x,bucket x))
    · intro x hx
      have h := (hs x (mem_sdiff.mp hx).1).2
      exact mem_product.mpr ⟨mem_image_of_mem f (mem_sdiff.mp hx).1,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))⟩
    · intro x hx y hy he
      obtain ⟨hf,hb⟩ := Prod.mk.inj he
      exact le_antisymm (short y hy x hx hb.symm hf.symm) (short x hx y hy hb hf)
  have hu : U.card ≤ ∑ i ∈ range H, (i+1+1) := by
    refine le_trans card_biUnion_le (sum_le_sum (fun i hi => ?_))
    have e := mem_range.mp hi
    exact hg (i+1) (by omega) (by omega)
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
  rw [he] at hu
  have sub : S ⊆ T ∪ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact le_trans (card_le_card sub) (le_trans (card_union_le _ _) (Nat.add_le_add ht hu))

theorem image_square {α : Type*} [DecidableEq α] {p : ℕ}
    (S : Finset ℕ) (f : ℕ → α) (hp : 5 ≤ p) (hw : 2*S.card+1=p)
    (hs : ∀ x ∈ S, 2 ≤ x ∧ x ≤ S.card+1)
    (hg : ∀ h : ℕ, 1 ≤ h → h < p →
      (S.filter (fun x => x+h ∈ S ∧ f x = f (x+h))).card ≤ h+1) :
    p+3 ≤ 8*(S.image f).card^2 + 8*(S.image f).card := by
  let k := (S.image f).card
  have hne : S.Nonempty := card_pos.mp (by omega)
  have hk : 0 < k := card_pos.mpr (hne.image f)
  have hks : k ≤ S.card := card_image_le
  have hb := packing_bound S f hs hg (H:=2*k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)] at hb
  change S.card ≤ k*((S.card-1)/(2*k)+1) + (2*k-1)*(2*k-1+3)/2 at hb
  have hd : 2*(k*((S.card-1)/(2*k)+1)) ≤ S.card-1+2*k := by
    rw [←mul_assoc,Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have e : (2*k-1)*(2*k-1+3)+2=4*k^2+2*k := by
    have l : 2*k-1+1=2*k := by omega
    nlinarith only [congrArg (fun x : ℕ => x*x) l,l]
  change p+3 ≤ 8*k^2+8*k
  omega

end Elastic.Stirling.Short.Rows
