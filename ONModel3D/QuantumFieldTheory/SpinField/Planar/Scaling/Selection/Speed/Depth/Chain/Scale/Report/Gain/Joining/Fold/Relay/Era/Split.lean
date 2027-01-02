module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Sweep
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals

/-! Reverse the final segment of the renewal identity and take the prescribed coefficient at every retained lag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Finset PowerSeries WordJet Lag
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ]
    (S : System Ω κ) (B R : ℝ) (O X : Ω → Direction) (n k : ℕ)
    {m : ℕ} {ρ A L : ℝ}

theorem split {n m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ range n, f i =
      (∑ i ∈ range (n-m), f i) + ∑ j ∈ range m, f (n-(j+1)) := by
  have ht := sum_range_add f (n-m) m
  rw [Nat.sub_add_cancel hm] at ht
  rw [ht, ← sum_range_reflect (fun i => f (n-m+i)) m]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  have hj' := mem_range.mp hj
  exact congrArg f (by omega)

/-- Keep exactly the first `m` arms, with the latest inner template at lag one. -/
def recent (T U : ℕ → κ → ℕ → ℝ) (m k : ℕ) :=
  ∑ q ∈ range (k+1), ∑ j ∈ range m, ∑ b, T j b q * U (j+1) b (k-q)

def arm (j : ℕ) (b : κ) (q : ℕ) := coeff q (S.term B O (n-(j+1)) n b)

def value (j : ℕ) (b : κ) (q : ℕ) := coeff q (S.column B R X (n-j) b)

theorem identity (hm : m ≤ n) :
    coeff k (observed S B R O X n) - recent (arm S B O n) (value S B R X n) m k =
      coeff k (observed S B R O (S.transfer 0 n X) n) +
      ∑ i ∈ range (n-m), ∑ b, coeff k (S.term B O i n b * S.column B R X i b) := by
  rw [observed,S.expansion,map_add,map_sum]
  simp_rw [map_sum]
  rw [split hm,← add_assoc,add_sub_assoc]
  suffices H : (∑ j ∈ range m, ∑ b, coeff k
      (S.term B O (n-(j+1)) n b * S.column B R X (n-(j+1)) b)) =
      recent (arm S B O n) (value S B R X n) m k by
    rw [H,sub_self,add_zero]
    rfl
  unfold recent arm value
  simp_rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
