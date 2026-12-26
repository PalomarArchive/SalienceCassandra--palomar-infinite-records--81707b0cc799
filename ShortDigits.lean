module

public import StirlingDelay
public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

namespace Elastic.Stirling.Short.Digits
variable {p : ℕ} [Fact p.Prime]

abbrev R (p : ℕ) := ZMod (p^3)
def red (p : ℕ) : R p →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) _
def z (p t j : ℕ) := t+p*(t+p*(t+p*j))
def H (p : ℕ) := p*(p+c p)-1
def T (p b : ℕ) : R p := (length p + b).choose (length p)
def U (p b : ℕ) : R p := (length p + 1 + b).choose (length p + 1)

lemma same (x y : R p) :
    (p:R p)^2*x = (p:R p)^2*y ↔ red p x = red p y := by
  have h := ZMod.natCast_zmod_val (x-y)
  rw [← sub_eq_zero,← mul_sub,← sub_eq_zero (a:=red p x),← map_sub,← h,
    map_natCast,← Nat.cast_pow,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff]
  conv_lhs => lhs; rw [pow_succ]
  exact Nat.mul_dvd_mul_iff_left (by have := (Fact.out : p.Prime).pos; positivity)

lemma zero (x : R p) : (p:R p)^2*x = 0 ↔ red p x = 0 := by
  simpa only [mul_zero,map_zero] using same x 0

lemma unit {a : ℕ} (h : (a:ZMod p) ≠ 0) : IsUnit (a : R p) := by
  rw [Ne,ZMod.natCast_eq_zero_iff] at h
  exact (ZMod.isUnit_iff_coprime _ _).mpr
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h).symm.pow_right 3)

lemma luc (a b m n : ℕ) (ha : a < p) (hb : b < p) :
    ((a+p*m).choose (b+p*n) : ZMod p) = a.choose b * (m.choose n:ZMod p) := by
  rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n:=a+p*m) (k:=b+p*n) (p:=p)
  simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos,
    Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,zero_add] using h

lemma hc (hp : 5 ≤ p) : 2*c p+3=p := by
  obtain ⟨a,ha⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  unfold c
  omega

omit [Fact p.Prime] in
lemma hh (hp : 5 ≤ p) : H p+1=p*(p+c p) := by
  unfold H
  have : 0 < p*(p+c p) := by positivity
  omega

omit [Fact p.Prime] in
lemma hlen (hp : 5 ≤ p) : length p+1 = p*H p := by
  have e := length_eq hp
  have f := congrArg (p*·) (hh hp)
  nlinarith

omit [Fact p.Prime] in
lemma Hz (hp : 5 ≤ p) : H p = p-1+p*(p+c p-1) := by
  have e := hh hp
  have h : p+c p = p+c p-1+1 := by omega
  conv_rhs at e => rw [h,Nat.mul_succ]
  omega

lemma Hu (hp : 5 ≤ p) : (H p:ZMod p) = -1 := by
  have h := congrArg (Nat.cast (R:=ZMod p)) (hh hp)
  push_cast at h
  rw [ZMod.natCast_self,zero_mul] at h
  exact eq_neg_iff_add_eq_zero.mpr h

lemma uvan (hp : 5 ≤ p) {t j i : ℕ} (ht : 1 ≤ t) (ht' : t < p) (hi : i ≤ t) :
    (p:R p)^2 * U p (z p t j - i) = 0 := by
  rw [zero,U,map_natCast]
  have e : length p+1+(z p t j-i) = t-i+p*((t-1)+p*(p+c p+(t+p*j))) := by
    have h := length_eq hp
    have a : p*t=p*(t-1)+p := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ht]
    unfold z
    nlinarith only [a,h,show t-i+i=t from Nat.sub_add_cancel hi,show t ≤ t+p*(t+p*(t+p*j)) by omega,
      Nat.sub_add_cancel (show i ≤ t+p*(t+p*(t+p*j)) by omega)]
  rw [e,hlen hp,←zero_add (p*H p),luc _ _ _ _ (by omega) (by omega),
    Hz hp,luc _ _ _ _ (by omega) (by omega),Nat.choose_eq_zero_of_lt (by omega : t-1 < p-1)]
  simp

omit [Fact p.Prime] in
lemma prev (b : ℕ) (hb : 1 ≤ b) :
    T p (b-1) + U p (b-2) = U p (b-1) ∨ b = 1 := by
  by_cases h : b = 1
  · exact Or.inr h
  left
  have eq := Nat.choose_succ_succ (length p+(b-1)) (length p)
  simp only [Nat.succ_eq_add_one] at eq
  rw [show length p+(b-1)+1=length p+1+(b-1) by omega,
    show (length p+(b-1)).choose (length p+1) =
      (length p+1+(b-2)).choose (length p+1) by congr 1;omega] at eq
  unfold T U
  rw [← Nat.cast_add,← eq]

omit [Fact p.Prime] in
lemma tstep (b : ℕ) (hb : 1 ≤ b) :
    T p b * b = T p (b-1) * (↑(length p+b) : R p) := by
  unfold T
  have e := Nat.choose_mul_succ_eq (length p+(b-1)) (length p)
  rw [show length p+(b-1)+1=length p+b by omega,Nat.add_sub_cancel_left] at e
  rw [← Nat.cast_mul,← Nat.cast_mul,e]

lemma one_digit (hp : 5 ≤ p) (j : ℕ) :
    2*T p (z p 1 j) = (p:R p)^2*H p*T p (z p 1 j-1) := by
  have e : length p + z p 1 j = p^2 * (p+c p+1+p*j) := by
    unfold z
    nlinarith only [length_eq hp]
  have hz : (z p 1 j : ZMod p) = 1 := by simp [z]
  have hf : (p:R p)^2*(2*↑(p+c p+1+p*j:ℕ)) = (p:R p)^2*(H p * (z p 1 j:R p)) := by
    rw [same,map_mul,map_mul,map_natCast,map_natCast,map_natCast,map_ofNat,hz,Hu hp]
    have hc' := congrArg (Nat.cast (R:=ZMod p)) (hc hp)
    push_cast at *
    rw [ZMod.natCast_self] at hc' ⊢
    linear_combination hc'
  apply (unit (show (z p 1 j:ZMod p) ≠ 0 by rw [hz]; exact one_ne_zero)).mul_right_cancel
  rw [mul_assoc 2,tstep _ (by unfold z;omega),e,Nat.cast_mul,Nat.cast_pow]
  linear_combination T p (z p 1 j-1) * hf

omit [Fact p.Prime] in
lemma trinomial (M b : ℕ) :
    (M+b).choose M * b.choose (p+1) * (p+1) =
      (M+b).choose (M+1+p) * ((M+1+p) * (M+p).choose p) := by
  have h := Nat.choose_mul (n:=M+b) (k:=M+1+p) (s:=M) (by omega)
  rw [Nat.add_sub_cancel_left,show M+1+p-M=p+1 by omega,
      Nat.choose_symm_of_eq_add (show M+1+p=M+(p+1) by omega)] at h
  rw [← h,mul_assoc,show M+1+p=M+p+1 by omega,← Nat.add_one_mul_choose_eq]

lemma row (hp : 5 ≤ p) {t : ℕ} (ht : t < p) (j : ℕ) :
    ((c p+t+p*(1+j)).choose (c p+p*1):ZMod p) =
      ((c p+t).choose (c p):ZMod p)*(1+j) := by
  have h := hc hp
  by_cases small : c p+t < p
  · rw [luc _ _ _ _ small (by omega)]
    simp
  let a := c p+t-p
  have ha : a < c p := by unfold a;omega
  have he : c p+t = a+p*1 := by unfold a;omega
  rw [show c p+t+p*(1+j)=a+p*(2+j) by rw [he]; ring,
    luc _ _ _ _ (by omega) (by omega),Nat.choose_eq_zero_of_lt ha,
    he,show (a+p*1).choose (c p)=(a+p*1).choose (c p+p*0) by simp,
    luc _ _ _ _ (by omega) (by omega),Nat.choose_eq_zero_of_lt ha]
  simp

lemma top (hp : 5 ≤ p) {t : ℕ} (ht : 1 ≤ t) (ht' : t < p) (j : ℕ) :
    ((length p+z p t j).choose (length p+1+p):ZMod p) =
      ((c p+t).choose (c p):ZMod p)*(1+j) := by
  have e : t-1+1=t := by omega
  have he : length p+z p t j=t-1+p*(t-1+p*(c p+t+p*(1+j))) := by
    unfold z
    linear_combination (norm := ring) length_eq hp - (p+1)*e
  rw [he,length_eq hp,show p^3+c p*p^2=0+p*(0+p*(c p+p*1)) by ring,
    luc _ _ _ _ (by omega) (by omega), luc _ _ _ _ (by omega) (by omega),row hp ht']
  simp

lemma bot (hp : 5 ≤ p) {t : ℕ} (ht : t < p) (j : ℕ) :
    ((z p t j).choose (p+1):ZMod p) = (t:ZMod p)^2 := by
  rw [z,show p+1=1+p*(1+p*0) by ring,luc _ _ _ _ (by omega) (by omega),
    luc _ _ _ _ (by omega) (by omega)]
  simp [pow_two]

lemma middle (hp : 5 ≤ p) :
    ((length p+p).choose p:ZMod p) = -1 := by
  have e : length p+p = p-1+p*H p := by have := hlen hp;omega
  rw [e]
  have h := luc (p-1) 0 (H p) 1 (p:=p) (by omega) (by omega)
  simpa [Hu hp] using h

lemma u2 (hp : 5 ≤ p) : IsUnit (2:R p) := by
  have h : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h;omega
  simpa using unit (mt (ZMod.natCast_eq_zero_iff 2 p).mp h)

def value (p t j : ℕ) : R p := -(c p:R p)*((c p+t).choose (c p))*(1+j)

lemma many_digit (hp : 5 ≤ p) {t : ℕ} (ht : 1 ≤ t) (ht' : t < p) (j : ℕ) :
    (t:R p)^2*T p (z p t j) = (p:R p)^2 * value p t j := by
  let b := z p t j
  let w := b.choose (p+1)*(p+1)
  let v := (length p+b).choose (length p+1+p) * (p+c p) * (length p+p).choose p
  have hw : (w:ZMod p) = (t:ZMod p)^2 := by
    unfold w b
    rw [Nat.cast_mul,bot hp ht',Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add,mul_one]
  have ha : T p b * w = (p:R p)^2 * v := by
    rw [T,← Nat.cast_mul,← Nat.cast_pow,← Nat.cast_mul]
    congr 1
    unfold w v
    rw [← mul_assoc,trinomial,length_eq hp]
    ring
  have hb : (p:R p)^2*((t:R p)^2*v) = (p:R p)^2*(value p t j*w) := by
    rw [same,map_mul,map_pow,map_natCast,map_mul,map_natCast,map_natCast,hw]
    unfold value v b
    rw [Nat.cast_mul,Nat.cast_mul,top hp ht ht',middle hp,Nat.cast_add,ZMod.natCast_self]
    simp only [map_mul,map_neg,map_natCast,map_add,map_one]
    ring
  have hu : (t:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le.mpr ht') (Nat.le_of_dvd ht h)
  apply (unit (hw ▸ pow_ne_zero 2 hu : (w:ZMod p) ≠ 0)).mul_right_cancel
  rw [mul_assoc ((t:R p)^2),ha, mul_assoc ((p:R p)^2)]
  linear_combination hb

lemma two_digit (hp : 5 ≤ p) (j : ℕ) :
    4*T p (z p 2 j) = (p:R p)^2 * value p 2 j := by
  simpa only [Nat.cast_ofNat,show (2:R p)^2=4 by norm_num] using
    many_digit hp (t:=2) (by omega) (by omega) j

omit [Fact p.Prime] in
lemma van_product {a b v x : R p} (u : IsUnit a) (h : a*b = (p:R p)^2*v)
    (hx : (p:R p)^2*x = (p:R p)^2) : x*b = b := by
  apply u.mul_left_cancel
  rw [mul_left_comm,h,←mul_assoc,mul_comm x,hx]

theorem distinct (hp : 5 ≤ p) :
    T p (z p 2 2) ≠ T p (z p 2 0) := by
  intro e
  have h := two_digit hp 2
  rw [e,two_digit hp,same,value,value] at h
  have nz (a : ℕ) (ha : 0 < a) (hb : a < p) : (a:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le.mpr hb) (Nat.le_of_dvd ha h)
  have cp := hc hp
  have cc : ((c p+2).choose (c p):ZMod p) ≠ 0 := by
    rw [Nat.choose_symm_of_eq_add (show c p+2=c p+2 by rfl)]
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro hd
    have hd' : p ∣ (c p+2).choose 2 * 2 := dvd_mul_of_dvd_left hd _
    rw [show 2=1+1 by rfl,Nat.choose_succ_right_eq,Nat.choose_one_right] at hd'
    rcases (Fact.out : p.Prime).dvd_mul.mp hd' with h' | h' <;>
      have := Nat.le_of_dvd (by omega) h' <;> omega
  simp only [map_mul,map_neg,map_natCast,map_add,map_one,Nat.cast_zero,Nat.cast_ofNat] at h
  have eq := mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (nz (c p) (by omega) (by omega))) cc) h
  have hh : (2:ZMod p) ≠ 0 := by simpa using nz 2 (by omega) (by omega)
  simp only [map_zero,map_ofNat] at eq
  exact hh (add_left_cancel eq.symm)

end Elastic.Stirling.Short.Digits
