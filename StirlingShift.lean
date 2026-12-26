module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Elastic.Stirling
open Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def S (k n : ℕ) : ℤ := Nat.stirlingSecond (n+1) k
def A (k n : ℕ) : ℤ := Nat.stirlingSecond (n+k-1) k
def Repair (k p e : ℕ) : Prop :=
  ∀ a m : ℕ, 0 < m → (p : ℤ)^(a+1) ∣
    (p : ℤ)^e * (A k (p^(a+1)*m) - A k (p^a*m))
def Exact (k p e : ℕ) : Prop := Repair k p e ∧ ∀ d, Repair k p d → e ≤ d

def Family {R : Type} [CommRing R] (f : ℕ → ℕ → R) : Prop :=
  (∀ n, f 0 n = 0) ∧ (∀ k n, f (k+1) (n+1) = ↑(k+1 : ℕ)*f (k+1) n + f k n)

lemma stir_family : Family S := by
  constructor
  · simp [S, Nat.stirlingSecond_succ_zero]
  · intro k n
    unfold S
    rw [Nat.stirlingSecond_succ_succ]
    push_cast
    ring

abbrev Stream (p : ℕ) := ℕ → ZMod p
def shift (p : ℕ) : Module.End (ZMod p) (Stream p) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fact p.Prime] in
lemma shift_pow (f : Stream p) (m n : ℕ) : ((shift p)^m) f n = f (n+m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((shift p)^m) f (n+1) = _
    rw [ih]; congr 1; omega

def block (p k b : ℕ) : (ZMod p)[X] :=
  ∏ i ∈ Finset.range b, (X - C (↑(k+i+1 : ℕ) : ZMod p))

lemma full_block (k : ℕ) : block p k p = X^p-X := by
  have hp : p.Prime := Fact.out
  let f : Fin p → ZMod p := fun i => (↑(k+i.val+1 : ℕ) : ZMod p)
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [ZMod.card]⟩
    intro x y e
    simp only [f, Nat.cast_add, Nat.cast_one, add_left_inj, add_right_inj] at e
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
    rw [Nat.ModEq, Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at h
    exact Fin.ext h
  let F := (X^p-X : (ZMod p)[X])
  have roots : F.roots = Finset.univ.val := by
    simpa [F,ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hm : F.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]; exact_mod_cast hp.one_lt
  have hcard : F.roots.card = F.natDegree := by
    rw [roots]; simp [F,natDegree_X_pow_sub_X hp.one_lt,ZMod.card]
  have ff := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  rw [roots] at ff
  unfold block
  rw [← Fin.prod_univ_eq_prod_range]
  exact (Equiv.prod_comp (Equiv.ofBijective f hf)
    (fun a : ZMod p => (X-C a))).trans ff

lemma act_block {f : ℕ → Stream p} (h : Family f) (k b : ℕ) :
    (aeval (shift p) (block p k b)) (f (k+b)) = f k := by
  induction b with
  | zero => simp [block]
  | succ b ih =>
    have he : block p k (b+1) = block p k b * (X-C (↑(k+b+1 : ℕ) : ZMod p)) :=
      by unfold block; rw [Finset.prod_range_succ]
    have step : (aeval (shift p) (X-C (↑(k+b+1 : ℕ) : ZMod p))) (f (k+b+1)) =
        f (k+b) := by
      funext n
      rw [map_sub, aeval_X, aeval_C,LinearMap.sub_apply, Module.algebraMap_end_apply]
      change f (k+b+1) (n+1) - ↑(k+b+1 : ℕ)*f (k+b+1) n = _
      rw [h.2]; ring
    rw [he,map_mul,mul_apply_eq_comp,← Nat.add_assoc,step,ih]

lemma act_drop {f : ℕ → Stream p} (h : Family f) (k : ℕ) :
    (aeval (shift p) (X^p-X : (ZMod p)[X])) (f k) = f (k-p) := by
  by_cases hk : p ≤ k
  · simpa [full_block, Nat.sub_add_cancel hk] using act_block h (k-p) p
  · let l := p-k
    have e : block p 0 p = block p 0 k * block p k l := by
      unfold block
      conv_lhs => rw [show Finset.range p = Finset.range (k+l) by rw [show k+l = p by unfold l;omega]]
      rw [Finset.prod_range_add]
      simp
    rw [← full_block 0,e,mul_comm,map_mul,mul_apply_eq_comp,
      show (aeval (shift p) (block p 0 k)) (f k) = f 0 by simpa using act_block h 0 k,
      Nat.sub_eq_zero_of_le (by omega : k ≤ p),show f 0=0 from funext h.1,map_zero]

lemma shift_difference {f : ℕ → Stream p} (h : Family f) (a k n : ℕ) :
    f k (n+p^(a+1)) - f k (n+p^a) = f (k-p^(a+1)) n := by
  have iter (b k : ℕ) :
      aeval (shift p) ((X^p-X : (ZMod p)[X])^b) (f k) = f (k-b*p) := by
    induction b generalizing k with
    | zero => simp
    | succ b ih =>
      rw [pow_succ,map_mul,mul_apply_eq_comp,act_drop h,ih,Nat.succ_mul,
        Nat.sub_sub,Nat.add_comm p]
  have eq := congrFun (iter (p^a) k) n
  rw [sub_pow_char_pow,← pow_mul,Nat.mul_comm p,← pow_succ,map_sub,map_pow,map_pow,aeval_X,
    LinearMap.sub_apply,Pi.sub_apply,shift_pow,shift_pow] at eq
  exact eq
end
end Elastic.Stirling
