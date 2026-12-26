module

public import RowsSpacing
public import RowsSize
public import RowsPacking
public import RowsScale

@[expose] public section

namespace Elastic.Stirling.Short.Rows
open Finset
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def positions (p : ℕ) := Icc 2 ((p+1)/2)

def different (p : ℕ) : ℕ := ((positions p).image (record p)).card

lemma position_iff (hp : 5 ≤ p) (t : ℕ) : t ∈ positions p ↔ live p t := by
  have := Digits.hc hp
  rw [positions,mem_Icc,live]
  omega

lemma position_count (hp : 5 ≤ p) : 2*(positions p).card+1=p := by
  have := Digits.hc hp
  rw [positions,Nat.card_Icc]
  omega

lemma position_bounds (hp : 5 ≤ p) {x : ℕ} (h : x ∈ positions p) : 2 ≤ x ∧ x < p := by
  have h' := (position_iff hp x).mp h
  unfold live at h'
  omega

theorem equal_at_distance (hp : 5 ≤ p) {h : ℕ} (hl : 1 ≤ h) (hu : h < p) :
    ((positions p).filter (fun x => x+h ∈ positions p ∧
      record p x = record p (x+h))).card ≤ h+1 := by
  apply spacing_count hp hl hu
  intro x hx
  obtain ⟨a,b,e⟩ := mem_filter.mp hx
  exact ⟨(position_iff hp _).mp a,(position_bounds hp b).2,e⟩

theorem diversity (hp : 5 ≤ p) :
    p+3 ≤ 8*(different p)^2 + 8*different p := by
  refine image_square (positions p) (record p) hp (position_count hp) ?_
    (fun h hl hu => equal_at_distance hp hl hu)
  intro x hx
  have := position_count hp
  rw [positions,mem_Icc] at hx
  omega

theorem equal_class_spacing (hp : 5 ≤ p) (S : Finset ℕ) (hs : S ⊆ positions p)
    (he : ∀ x ∈ S, ∀ y ∈ S, record p x = record p y)
    (h : ℕ) (hl : 1 ≤ h) (hu : h < p) :
    (S.filter (fun x => x+h ∈ S)).card ≤ h+1 := by
  apply spacing_count hp hl hu
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact ⟨(position_iff hp _).mp (hs a),(position_bounds hp (hs b)).2,he _ a _ b⟩

theorem class_window (hp : 5 ≤ p) (S : Finset ℕ) (hs : S ⊆ positions p)
    (he : ∀ x ∈ S, ∀ y ∈ S, record p x = record p y) {H : ℕ} (hH : H < p) :
    S.card ≤ (p-1)/(H+1)+1 + H*(H+3)/2 :=
  class_bound_sharp S (fun _ hx => (position_bounds hp (hs hx)).2)
    (equal_class_spacing hp S hs he) hH

theorem multiplicity (hp : 5 ≤ p) (S : Finset ℕ) (hs : S ⊆ positions p)
    (he : ∀ x ∈ S, ∀ y ∈ S, record p x = record p y)
    {H : ℕ} (hH : 1 ≤ H) (hu : H ≤ p) (h3 : p ≤ H^3) :
    2*S.card + 2 ≤ 3*H^2+H :=
  class_cube S (fun _ hx => (position_bounds hp (hs hx)).2)
    (equal_class_spacing hp S hs he) hH hu h3

theorem count_from_one (hp : 5 ≤ p) :
    different p = ((positions p).image (fun i => slope p i)).card := by
  let f : (ℕ → Digits.R p) → ZMod p := fun r => digit p (r 0)
  have h : (positions p).image (fun i => slope p i) = ((positions p).image (record p)).image f := by
    rw [image_image]
    apply image_congr
    intro x hx
    obtain ⟨l,u⟩ := position_bounds hp hx
    change slope p x = W p x 0
    simp [digit_formula hp (by omega : 1 ≤ x) u]
  rw [different,h]
  symm
  apply card_image_of_injOn
  intro r hr s hs e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
  obtain ⟨lx,ux⟩ := position_bounds hp hx
  obtain ⟨ly,uy⟩ := position_bounds hp hy
  change W p x 0 = W p y 0 at e
  rw [whole hp (by omega) ux (by omega) uy]
  simpa [digit_formula hp (by omega : 1 ≤ x) ux,digit_formula hp (by omega : 1 ≤ y) uy] using e

end
end Elastic.Stirling.Short.Rows
