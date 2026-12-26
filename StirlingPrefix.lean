module

public import StirlingShift

@[expose] public section

namespace Elastic.Stirling
def table (p : Nat) : Nat → Nat → Nat
| 0 => fun n => if n=0 then 1 else 0
| k+1 => fun n => Nat.rec 1 (fun i v => ((k+1)*v + table p k (i+1))%p) n
theorem table_correct (p k n : ℕ) (hp : 1 < p) :
    table p k n = Nat.stirlingSecond (k+n) k % p := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [table,Nat.stirlingSecond,Nat.mod_eq_of_lt hp]
    | succ n => simp [table,Nat.stirlingSecond_succ_zero]
  | succ k ih =>
    induction n with
    | zero => simp [table,Nat.stirlingSecond_self,Nat.mod_eq_of_lt hp]
    | succ n hn =>
      rw [show table p (k+1) (n+1)=((k+1)*table p (k+1) n + table p k (n+1))%p by rfl,ih,hn,Nat.add_succ (k+1) n,Nat.stirlingSecond_succ_succ,
        show k+(n+1)=k+1+n by omega]
      rw [Nat.add_mod, Nat.mul_mod_mod, Nat.mod_mod, ← Nat.add_mod]
end Elastic.Stirling
