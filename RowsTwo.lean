module

public import RowsSmall

@[expose] public section

namespace Elastic.Stirling.Short.Rows

theorem two_seed :
    (List.range 12).all (fun i => table 8 i (50-i) == table 8 i (18-i)) = true := by
  decide +kernel

lemma two_period (n i : ℕ) (hi : i ≤ 11) :
    Nat.stirlingSecond (50+n) i ≡ Nat.stirlingSecond (18+n) i [MOD 8] := by
  induction n generalizing i with
  | zero =>
    have h := List.all_eq_true.mp two_seed i (List.mem_range.mpr (by omega))
    rw [beq_iff_eq,table_correct _ _ _ (by decide),table_correct _ _ _ (by decide),
        show i+(50-i)=50 by omega,show i+(18-i)=18 by omega] at h
    exact h
  | succ n ih =>
    cases i with
    | zero =>
      rw [Nat.add_succ 50 n,Nat.add_succ 18 n,Nat.stirlingSecond_succ_zero,Nat.stirlingSecond_succ_zero]
    | succ i =>
      rw [Nat.add_succ 50 n,Nat.add_succ 18 n,Nat.stirlingSecond_succ_succ,Nat.stirlingSecond_succ_succ]
      exact ((ih (i+1) hi).mul_left _).add (ih i (by omega))

lemma two_reduce (n q : ℕ) :
    Nat.stirlingSecond (18+n+32*q) 11 ≡ Nat.stirlingSecond (18+n) 11 [MOD 8] := by
  induction q with
  | zero => rw [mul_zero,add_zero]
  | succ q ih =>
    rw [show 18+n+32*(q+1)=50+(n+32*q) by omega]
    exact (two_period _ 11 le_rfl).trans (by rw [← Nat.add_assoc]; exact ih)

lemma two_values : (List.range 4).all (fun i =>
    table 8 11 (7+8*i) == if i%2 = 0 then 4 else 0) = true := by
  decide +kernel

theorem two_value (j : ℕ) :
    (A (column 2) ((1+(2-1)*j)*2^3) : ZMod (2^3)) =
      if j%2=0 then 4 else 0 := by
  have h := List.all_eq_true.mp two_values (j%4)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [beq_iff_eq,table_correct _ _ _ (by decide),← Nat.add_assoc,show (j%4)%2=j%2 by omega] at h
  rw [A,show column 2=11 by decide,show (1+(2-1)*j)*2^3+11-1=18+8*(j%4)+32*(j/4) by omega,
    Int.cast_natCast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr (two_reduce _ _)]
  split <;> rename_i e
  · rw [ite_eq_left e] at h
    exact (ZMod.natCast_eq_natCast_iff _ 4 _).mpr h
  · rw [ite_eq_right e] at h
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)

end Elastic.Stirling.Short.Rows
