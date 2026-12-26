module

public import Rows

@[expose] public section

namespace Elastic.Stirling.Short.Rows

def quad (a : ℕ) := 7*a^2 + 6*a + 2

variable {p a : ℕ} [Fact p.Prime]

lemma adjacent_step (hp : 5 ≤ p) (a : ℕ) :
    2*↑(a+1:ℕ)*((c p+(a+1)).choose (c p):ZMod p) =
    (2*(a:ZMod p)-1)*((c p+a).choose (c p):ZMod p) := by
  have h := congrArg (Nat.cast (R:=ZMod p)) (Digits.hc hp)
  push_cast at h
  rw [ZMod.natCast_self] at h
  have e := Nat.choose_mul_succ_eq (c p+a) (c p)
  rw [Nat.add_assoc,Nat.add_sub_cancel_left] at e
  have f := congrArg (Nat.cast (R:=ZMod p)) e
  simp only [Nat.cast_mul] at f
  have g : 2*(↑(c p+(a+1):ℕ):ZMod p) - (2*(a:ZMod p)-1) = 0 := by
    push_cast
    linear_combination h
  linear_combination ((c p+a).choose (c p):ZMod p)*g - 2*f

theorem adjacent_iff (hp : 5 ≤ p) (ha : live p a) (hu : a+1 < p) :
    record p a = record p (a+1) ↔ p ∣ quad a := by
  have hc := ha.1
  have hz : ((c p+a).choose (c p):ZMod p) ≠ 0 :=
    fun h => (not_le.mpr ha.2) ((Digits.active hp (by omega)).mp h)
  have hn : (2:ZMod p) ≠ 0 := by simpa using nz (p:=p) (t:=2) (by omega) (by omega)
  have hu' := mul_ne_zero hn (nz (by omega) hu)
  have e := adjacent_step (p:=p) hp a
  rw [binomial_test hp hc (by omega) (by omega) hu,← ZMod.natCast_eq_zero_iff]
  conv_lhs => rw [←mul_right_inj' hu',←sub_eq_zero]
  conv_rhs => rw [← mul_eq_zero_iff_right hz]
  have h :
      2*(↑(a+1:ℕ):ZMod p)*((a+1:ℕ)^2*((c p+a).choose (c p):ZMod p)) -
      2*(↑(a+1:ℕ):ZMod p)*((a:ZMod p)^2*((c p+(a+1)).choose (c p):ZMod p)) =
      (quad a:ZMod p)*((c p+a).choose (c p):ZMod p) := by
    unfold quad
    push_cast at e ⊢
    linear_combination -(a:ZMod p)^2*e
  rw [h]

theorem adjacent_square (hp : 5 ≤ p) (ha : live p a) (hu : a+1 < p) (hne : p ≠ 7) :
    record p a = record p (a+1) ↔ (7*(a:ZMod p)+3)^2 = -5 := by
  have hn : ¬ p ∣ 7 := by
    intro h
    rcases (show Nat.Prime 7 by decide).eq_one_or_self_of_dvd p h with h|h
    · omega
    exact hne h
  rw [adjacent_iff hp ha hu,eq_neg_iff_add_eq_zero]
  have he : (7*(a:ZMod p)+3)^2 + 5 = ↑(7 * quad a:ℕ) := by
    unfold quad
    push_cast
    ring
  rw [he,ZMod.natCast_eq_zero_iff,(Fact.out : p.Prime).dvd_mul]
  simp [hn]

omit [Fact p.Prime] in
theorem adjacent_seven (ha : live 7 a) (hu : a+1 < 7) :
    record 7 a = record 7 (a+1) ↔ a=2 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [adjacent_iff (by decide) ha hu,quad]
  omega

lemma next_live (hp : 5 ≤ p) (ha : live p a) (hu : a+1 < p)
    (e : record p a = record p (a+1)) : live p (a+1) := by
  have h := ha.1
  rw [← slope_ne_zero hp (by omega) hu,← (whole hp (by omega) (by omega) (by omega) hu).mp e]
  exact (slope_ne_zero hp (by omega) (by omega)).mpr ha

lemma common_root (hp : 5 ≤ p) (hu : a < p) (h : p ∣ quad a) (h' : p ∣ quad (a+1)) :
    p=23 ∧ a=4 := by
  have hx : p ∣ 14*a+13 := by
    rw [show 14*a+13=quad (a+1)-quad a by
      symm
      apply Nat.sub_eq_of_eq_add'
      unfold quad;ring]
    exact Nat.dvd_sub h' h
  have hy : p ∣ 69 := by
    have eq : 28*quad a + (14*a+13) = 14*a*(14*a+13) + 69 := by unfold quad;ring
    have s := dvd_add (dvd_mul_of_dvd_right h 28) hx
    rw [eq] at s
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hx _)).mp s
  rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 3*23 from hy) with d|d
  · have := Nat.le_of_dvd (by decide : 0 < 3) d; omega
  have pe := ((show Nat.Prime 23 by decide).eq_one_or_self_of_dvd p d).resolve_left (by omega)
  subst p
  omega

theorem triple_iff (hp : 5 ≤ p) (ha : live p a) (hu : a+2 < p) :
    (record p a = record p (a+1) ∧ record p (a+1) = record p (a+2)) ↔
      p=23 ∧ a=4 := by
  constructor
  · rintro ⟨h,h'⟩
    have hn := next_live hp ha (by omega) h
    exact common_root hp (by omega) ((adjacent_iff hp ha (by omega)).mp h)
      ((adjacent_iff hp hn hu).mp h')
  rintro ⟨rfl,rfl⟩
  exact ⟨(adjacent_iff hp ha (by decide)).mpr (by decide),
    (adjacent_iff hp (a:=5) (by unfold live c;decide) hu).mpr (by decide)⟩

omit [Fact p.Prime] in
theorem triple_slope :
    letI : Fact (Nat.Prime 23) := ⟨by decide⟩
    slope 23 4 = 4 ∧ slope 23 5 = 4 ∧ slope 23 6 = 4 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h : live 23 4 := by unfold live c;decide
  have e := (triple_iff (p:=23) (by decide) h (by decide)).mpr ⟨rfl,rfl⟩
  have h45 := (whole (p:=23) (a:=4) (b:=5) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mp e.1
  have h56 := (whole (p:=23) (a:=5) (b:=6) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mp e.2
  have h4 : slope 23 4 = 4 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (nz (p:=23) (t:=4) (by decide) (by decide)))
    rw [slope_scale (by decide) (by decide)]
    decide +kernel
  exact ⟨h4,h45.symm.trans h4,h56.symm.trans (h45.symm.trans h4)⟩

theorem no_four (hp : 5 ≤ p) (ha : live p a) (hu : a+3 < p) :
    ¬(record p a = record p (a+1) ∧ record p (a+1) = record p (a+2) ∧
       record p (a+2) = record p (a+3)) := by
  rintro ⟨h,h',h''⟩
  have hf := (triple_iff hp ha (by omega)).mp ⟨h,h'⟩
  have hg := (triple_iff hp (next_live hp ha (by omega) h) hu).mp ⟨h',h''⟩
  omega

end Elastic.Stirling.Short.Rows
