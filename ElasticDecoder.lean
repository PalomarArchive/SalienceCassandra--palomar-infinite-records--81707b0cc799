module

public import Mathlib.Data.Set.Function

@[expose] public section

noncomputable section
open scoped Classical
namespace Elastic

variable {X Y Z A B : Type*}

/-- Refining an observation never identifies a pair it once separated. -/
def Refines (f : X → A) (o : X → Y) : Prop :=
  ∀ x y, f x = f y → o x = o y

/-- The same target value must be attached to every realized reading. -/
theorem decoder_iff (o : X → Y) (g : X → Z) :
    Refines o g ↔ ∃ d : Set.range o → Z, ∀ x, d ⟨o x, x, rfl⟩ = g x := by
  constructor
  · intro h
    let rep : Set.range o → X := fun y => Classical.choose y.property
    exact ⟨fun y => g (rep y), fun x => h _ _ (Classical.choose_spec
      (show ∃ t, o t = o x from ⟨x, rfl⟩))⟩
  · rintro ⟨d, h⟩ x y he
    rw [← h x, ← h y]
    exact congrArg d (Subtype.ext he)

end Elastic
end
