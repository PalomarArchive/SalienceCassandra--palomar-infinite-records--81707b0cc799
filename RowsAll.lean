module

public import Rows
public import RowsCatalan
public import RowsTwo

@[expose] public section

namespace Elastic.Stirling.Short.Rows
open Digits
variable {p a b : ℕ} [Fact p.Prime]

theorem pair_test (hp : 5 ≤ p) (ha : 2 ≤ a) (hab : a < b) (hb : b < p) :
    record p a = record p b ↔ p ∣ gap a b :=
  (binomial_test hp ha (by omega) (by omega) hb).trans
    (gap_iff hp (by omega) hab hb)

/-- The exceptional row 1 cannot be tested by substituting it into the
    Catalan expression. Its collisions are precisely the silent rows. -/
theorem first_test (hp : 5 ≤ p) (hb : 2 ≤ b) (hu : b < p) :
    record p 1 = record p b ↔ p ≤ c p+b := by
  have h := (silence hp (t:=1) le_rfl (by omega)).mpr (by simp [live])
  rw [h,eq_comm,silence hp (by omega) hu,live]
  omega

theorem all_primes (ha : 1 ≤ a) (hab : a < b) (hb : b < p) :
    record p a = record p b ↔
      p < 5 ∨ (a=1 ∧ p ≤ c p+b) ∨ (2 ≤ a ∧ p ∣ gap a b) := by
  by_cases hp : p < 5
  · exact iff_of_true (funext (small_prime_same hp ha (by omega) (by omega) hb))
      (Or.inl hp)
  rcases ha.eq_or_lt with h|h
  · subst a;rw [first_test (by omega) (by omega) hb];omega
  rw [pair_test (by omega) (by omega) hab hb];omega

theorem one_turn_suffices (ha : 1 ≤ a) (ha' : a < p) (hb : 1 ≤ b) (hb' : b < p) :
    record p a = record p b ↔ record p a 0 = record p b 0 := by
  by_cases h : p < 5
  · have e : record p a = record p b := funext (small_prime_same h ha ha' hb hb')
    simp [e]
  exact first_observation (by omega) ha ha' hb hb'

theorem any_collision :
    (∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b < p ∧ record p a = record p b) ↔ 2 < p := by
  constructor
  · rintro ⟨a,b,h,g,k,_⟩;omega
  intro h
  refine ⟨1,p-1,by omega,by omega,by omega,?_⟩
  rw [all_primes (by omega) (by omega) (by omega)]
  by_cases hp : p < 5
  · exact Or.inl hp
  right;left
  have := hc (show 5 ≤ p by omega)
  exact ⟨rfl,by omega⟩

theorem seven_only (hp : 5 ≤ p) :
    record p 2 = record p 3 ↔ p = 7 := by
  rw [pair_test hp (by omega) (by omega) (by omega),
      show gap 2 3 = 28 by
        have h := cat_step 0
        have h1 := cat_step 1
        norm_num [gap] at *
        omega]
  constructor
  · intro h
    rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 4*7 by exact h) with h4|h7
    · have := Nat.le_of_dvd (by decide : 0 < 4) h4;omega
    rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd p h7 with h1|h1 <;> omega
  · rintro rfl;decide

theorem finite_pair_bound (hp : 5 ≤ p) (ha : 2 ≤ a) (hab : a < b)
    (hb : b < p) (he : record p a = record p b) : p ≤ gap a b :=
  Nat.le_of_dvd (gap_pos (by omega) hab) ((pair_test hp ha hab hb).mp he)

theorem informative_pair (hp : 5 ≤ p) (ha : 1 ≤ a) (hab : a < b) (hb : b < p) :
    (record p a = record p b ∧ record p a ≠ 0) ↔
    2 ≤ a ∧ 2*b ≤ p+1 ∧ p ∣ gap a b := by
  have := hc hp
  constructor
  · rintro ⟨h,k⟩
    have ha' : live p a := by
      by_contra e; exact k ((silence hp ha (by omega)).mpr e)
    have hb' : live p b := by
      by_contra e; exact k (h.trans ((silence hp (by omega) hb).mpr e))
    unfold live at *
    exact ⟨ha'.1, by omega,(pair_test hp ha'.1 hab hb).mp h⟩
  rintro ⟨h,k,e⟩
  refine ⟨(pair_test hp h hab hb).mpr e,?_⟩
  rw [Ne,silence hp ha (by omega),live]
  omega

/-- The product is taken before reduction. All factors are positive. -/
def discriminant (n : ℕ) : ℕ :=
  ∏ b ∈ Finset.Icc 3 n, ∏ a ∈ Finset.Ico 2 b, gap a b

theorem active_existence (hp : 5 ≤ p) :
    (∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b < p ∧ record p a = record p b ∧ record p a ≠ 0)
      ↔ p ∣ discriminant ((p+1)/2) := by
  have hpr := (Nat.prime_iff.mp (Fact.out : p.Prime))
  rw [discriminant,Prime.dvd_finsetProd_iff hpr]
  constructor
  · rintro ⟨a,b,ha,hab,hb,e⟩
    obtain ⟨h,k,hg⟩ := (informative_pair hp ha hab hb).mp e
    refine ⟨b,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [Prime.dvd_finsetProd_iff hpr]
    exact ⟨a,Finset.mem_Ico.mpr ⟨h,hab⟩,hg⟩
  · rintro ⟨b,hb,hd⟩
    rw [Prime.dvd_finsetProd_iff hpr] at hd
    obtain ⟨a,ha,e⟩ := hd
    rw [Finset.mem_Icc] at hb
    rw [Finset.mem_Ico] at ha
    exact ⟨a,b,by omega,by omega,by omega,
      (informative_pair hp (by omega) ha.2 (by omega)).mpr ⟨ha.1,by omega,e⟩⟩

end Elastic.Stirling.Short.Rows
