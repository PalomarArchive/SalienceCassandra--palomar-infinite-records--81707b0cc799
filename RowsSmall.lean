module

public import StirlingCompression
public import StirlingFamily
public import StirlingPrefix

@[expose] public section

namespace Elastic.Stirling.Short.Rows
open Elastic.Stirling.Lists

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 18000 in
theorem three_seed :
    (List.range 6).all (fun v => table 27 70 (27*(v+1)-1) == 0) = true := by
  decide +kernel

lemma seed_dvd (m : ℕ) (hm : 0 < m) (hm' : m ≤ 6) :
    (3:ℤ)^3 ∣ A 70 (3^3*m) := by
  have h := List.all_eq_true.mp three_seed (m-1) (List.mem_range.mpr (by omega))
  rw [beq_iff_eq, Nat.sub_add_cancel hm,table_correct _ _ _ (by decide),
    show 70+(27*m-1) = 3^3*m+70-1 by omega] at h
  change ((27:ℕ):ℤ) ∣ (↑(Nat.stirlingSecond (3^3*m+70-1) 70):ℤ)
  rw [Int.natCast_dvd_natCast]
  exact Nat.dvd_of_mod_eq_zero h

theorem three_samples (m : ℕ) (hm : 0 < m) : (3:ℤ)^3 ∣ A 70 (3^3*m) := by
  obtain ⟨w,hw⟩ := has_numerator (d:=26) (R:=3) (k:=70) (by decide) (by decide) (by decide)
  obtain ⟨u,v,hu,hu',rfl⟩ : ∃ u v : ℕ, 1 ≤ u ∧ u ≤ 2 ∧ m=u+2*v :=
    ⟨(m-1)%2+1,(m-1)/2,by omega,by omega,by omega⟩
  apply (hw _).dvd_iff.mpr
  apply Lists.forward (f:=fun j => compressed 26 w (3^3*(u+2*j)))
    (b:=width 26 3 3) _ _ v
  · exact fun j => compressed_diff (by decide) hu (le_refl 3) 3 j w
  · intro j hj
    rw [show width 26 3 3=3 by decide] at hj
    exact (hw _).dvd_iff.mp (seed_dvd _ (by omega) (by omega))

theorem three_zero (t j : ℕ) (ht : 1 ≤ t) :
    (A (column 3) ((t+(3-1)*j)*3^3) : ZMod (3^3)) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,show column 3 = 70 by decide,
    Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm]
  exact three_samples _ (by omega)

theorem small_prime_same {p a b : ℕ} [Fact p.Prime] (hp : p<5)
    (ha : 1≤a) (ha' : a<p) (hb : 1≤b) (hb' : b<p) (j : ℕ) :
    (A (column p) ((a+(p-1)*j)*p^3) : ZMod (p^3)) =
    (A (column p) ((b+(p-1)*j)*p^3) : ZMod (p^3)) := by
  have hpr : p.Prime := Fact.out
  have h4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hpr)
  by_cases h : p = 3
  · subst p; rw [three_zero _ _ ha,three_zero _ _ hb]
  rw [show a=b by omega]

end Elastic.Stirling.Short.Rows
