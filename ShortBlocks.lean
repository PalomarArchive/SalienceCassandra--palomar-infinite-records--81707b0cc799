module

public import ShortBlocksBase
public import ShortBlocksSum

@[expose] public section

namespace Elastic.Stirling.Short
open Finset Polynomial
noncomputable section

def den (p k : ℕ) : (ZMod (p^3))[X] :=
  ∏ i ∈ range k, (1 - C (↑(i+1:ℕ):ZMod (p^3))*X)

namespace Center

lemma den_strip (p n : ℕ) :
    den p (p*n) = ∏ j ∈ range n, strip (ZMod (p^3)) p j p := by
  induction n with
  | zero => simp [den]
  | succ n ih =>
    rw [Nat.mul_succ,prod_range_succ,← ih]
    unfold den strip
    rw [prod_range_add]
    simp only [Nat.add_assoc]

lemma cube_zero (p : ℕ) : (p:(ZMod (p^3))[X])^3=0 := by
  have hz : (p:ZMod (p^3))^3=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  simpa using congrArg (C : ZMod (p^3) →+* (ZMod (p^3))[X]) hz

lemma expand (p q m : ℕ) :
    ∃ L Q : (ZMod (p^3))[X], ∀ j : ℕ, strip (ZMod (p^3)) p j m =
      strip (ZMod (p^3)) p q m +
        ((p:(ZMod (p^3))[X])*((j:(ZMod (p^3))[X])-(q:(ZMod (p^3))[X])))*L + ((p:(ZMod (p^3))[X])*((j:(ZMod (p^3))[X])-(q:(ZMod (p^3))[X])))^2*Q := by
  induction m with
  | zero => exact ⟨0,0,by simp [strip]⟩
  | succ m ih =>
    obtain ⟨L,Q,h⟩ := ih
    let F (j : ℕ) : (ZMod (p^3))[X] := 1 - C (↑(p*j+(m+1):ℕ):ZMod (p^3))*X
    have hs (j : ℕ) : strip (ZMod (p^3)) p j (m+1) = strip (ZMod (p^3)) p j m * F j := by
      unfold strip F; rw [prod_range_succ]
    refine ⟨L*F q-strip (ZMod (p^3)) p q m * X, Q*F q-L*X,?_⟩
    intro j
    let z := (p:(ZMod (p^3))[X])*((j:(ZMod (p^3))[X])-(q:(ZMod (p^3))[X]))
    have hz : z^3=0 := by unfold z; rw [mul_pow,cube_zero,zero_mul]
    have hf : F j = F q-z*X := by
      unfold F z
      push_cast
      simp only [map_add,map_mul,map_natCast,map_one]
      ring
    rw [hs,hs q,h j,hf]
    unfold z at hz
    linear_combination -Q*X*hz

variable {p : ℕ} [Fact p.Prime]

lemma cast_unit {m : ℕ} (h : ¬ p ∣ m) : IsUnit (m:(ZMod (p^3))[X]) := by
  have hp : p.Prime := Fact.out
  have hu : IsUnit (m:ZMod (p^3)) := (ZMod.isUnit_iff_coprime _ _).mpr
    ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right 3)
  simpa using (hu.map (C : ZMod (p^3) →+* (ZMod (p^3))[X]))

end Center
open Center

variable {p : ℕ} [Fact p.Prime]

theorem den_blocks (hp : 5 ≤ p) (H : ℕ) :
    ∃ G : (ZMod (p^3))[X], G.natDegree ≤ p ∧
    den p (p*(p*H)) = (1-X^(p-1))^(p*H) + C ((p:ZMod (p^3))^2)*(1-X^(p-1))^(p*H-1)*G ∧
    2*(p:ZMod (p^3))^2*G.coeff p = (p:ZMod (p^3))^2*(H:ZMod (p^3)) := by
  have hpr : p.Prime := Fact.out
  obtain ⟨q,hq⟩ := hpr.odd_of_ne_two (by omega)
  obtain ⟨B,hdeg,hB,hc⟩ := centered_strip hq.symm
  refine ⟨C (H:ZMod (p^3))*B,(natDegree_C_mul_le _ _).trans hdeg,?_,?_⟩
  · have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h;omega
    have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h;omega
    have h6 : ¬ p ∣ 6 := fun h => (hpr.dvd_mul.mp (show p ∣ 2*3 from h)).elim h2 h3
    have hu : IsUnit (2:(ZMod (p^3))[X]) := by simpa using cast_unit h2
    have hv : IsUnit (6:(ZMod (p^3))[X]) := by simpa using cast_unit h6
    have hq' : 2*(q:(ZMod (p^3))[X])+1=p := by
      simpa using congrArg (fun n : ℕ => (n:(ZMod (p^3))[X])) hq.symm
    obtain ⟨L,Q,he⟩ := expand p q p
    rw [den_strip]
    simp only [hB] at he
    simp only [he,C_pow,map_natCast]
    exact centered _ _ _ _ _ _ _ _ (Nat.cast_mul _ _) hq' (cube_zero p) hu hv
  · rw [coeff_C_mul]
    linear_combination (H:ZMod (p^3))*hc

end
end Elastic.Stirling.Short
