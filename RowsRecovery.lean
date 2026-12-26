module

public import RowsRotation

@[expose] public section

namespace Elastic.Stirling.Short.Rows
variable {p a b r : ℕ} [Fact p.Prime]

def readings (p t j : ℕ) := (W p t 0,scaled p t j)

lemma vanishes (hp : 5 ≤ p) (ha : 1 ≤ a) (ha' : a < p) :
    W p a 0 = 0 ↔ ¬live p a := by
  rw [digit_formula hp ha ha',Nat.cast_zero,add_zero,mul_one,←slope_ne_zero hp ha ha']
  simp

theorem readings_iff (hp : 5 ≤ p) (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) (j : ℕ) :
    readings p a j = readings p b j ↔ a=b ∨ (¬live p a ∧ ¬live p b) := by
  rw [readings,readings,Prod.mk.injEq]
  constructor
  · rintro ⟨h,k⟩
    have e : record p a = record p b := by
      rw [whole hp ha ha' hb hb']
      simpa [digit_formula hp ha ha',digit_formula hp hb hb'] using h
    rcases (scaled_collision hp ha ha' hb hb' e j).mp k with l|l
    · exact Or.inl l
    exact Or.inr ⟨(silence hp ha ha').mp l,(silence hp hb hb').mp (e.symm.trans l)⟩
  · rintro (rfl|⟨h,k⟩)
    · simp
    rw [(vanishes hp ha ha').mpr h,(vanishes hp hb hb').mpr k,
        scale_formula hp ha ha',scale_formula hp hb hb']
    rw [←slope_ne_zero hp ha ha',ne_eq,not_not] at h
    rw [←slope_ne_zero hp hb hb',ne_eq,not_not] at k
    simp [h,k]

/-- The first reading selects the site of the next observation.
    A live reading needs just the scale probe. A silent one needs both
    readings at the rotated position. The unused coordinate is padded by zero. -/
def adaptive (p t r j : ℕ) : ZMod p × ZMod p × ZMod p :=
  if W p t 0 = 0 then (0,readings p (rot p t r) j)
  else (W p t 0,0,scaled p t j)

def blind (p t r : ℕ) : Prop := ¬live p t ∧ ¬live p (rot p t r)

theorem adaptive_iff (hp : 5 ≤ p) (ha : 1 ≤ a) (ha' : a < p)
    (hb : 1 ≤ b) (hb' : b < p) (hr : r < p-1) (j : ℕ) :
    adaptive p a r j = adaptive p b r j ↔ a=b ∨ (blind p a r ∧ blind p b r) := by
  by_cases e : a=b
  · simp [e]
  obtain ⟨h₁,h₂⟩ := rot_valid hp ha ha' hr
  obtain ⟨h₃,h₄⟩ := rot_valid hp hb hb' hr
  have k : rot p a r ≠ rot p b r := fun h => e (rot_inj hp ha ha' hb hb' hr h)
  by_cases u : W p a 0 = 0 <;> by_cases v : W p b 0 = 0
  · simp [adaptive,u,v,readings_iff hp h₁ h₂ h₃ h₄,blind,e,k,
      (vanishes hp ha ha').mp u,(vanishes hp hb hb').mp v]
  · simp [adaptive,u,v,Ne.symm v,e,blind,←vanishes hp hb hb']
  · simp [adaptive,u,v,e,blind,←vanishes hp ha ha']
  · have h : readings p a j ≠ readings p b j := by
      rw [Ne,readings_iff hp ha ha' hb hb',←vanishes hp ha ha']
      simp [e,u]
    simpa [adaptive,u,v,e,blind,←vanishes hp ha ha',readings] using h

abbrev Site (p : ℕ) := {t : ℕ // 1 ≤ t ∧ t < p}
def experiment (p r j : ℕ) (t : Site p) := adaptive p t.val r j

theorem rotation_test (hp : 5 ≤ p) (hr : r < p-1) (j : ℕ) :
    Function.Injective (experiment p r j) ↔ (p-1)/2 ≤ r+1 ∧ r ≤ (p-1)/2+1 := by
  rw [←blind_unique_iff hp hr]
  constructor
  · intro h a b u v w x y z q s
    exact congrArg Subtype.val (h (a₁:=⟨a,u,v⟩) (a₂:=⟨b,w,x⟩)
      ((adaptive_iff hp u v w x hr j).mpr (.inr ⟨⟨y,z⟩,q,s⟩)))
  · intro h a b he
    obtain ⟨u,v⟩ := a.property
    obtain ⟨w,x⟩ := b.property
    apply Subtype.ext
    rcases (adaptive_iff hp u v w x hr j).mp he with e|⟨⟨y,z⟩,q,s⟩
    · exact e
    exact h _ _ u v w x y z q s

theorem complete_recovery (hp : 5 ≤ p) (j : ℕ) :
    ∃ d : Set.range (experiment p ((p-1)/2) j) → Site p,
      ∀ t, d ⟨experiment p ((p-1)/2) j t,t,rfl⟩ = t := by
  have h := (rotation_test hp (r:=(p-1)/2) (by omega) j).mpr (by omega)
  exact (Elastic.decoder_iff _ id).mp (fun _ _ e => h e)

end Elastic.Stirling.Short.Rows
