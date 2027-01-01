module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Emit
import Mathlib.Tactic.Abel

/-! Sum the single-mark identities over a finite arm. At each
radius the next emitted coefficient is determined by the
surviving old graph together with all earlier emissions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Unroll

variable {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ}

theorem sum_steps (value : ℕ → ℝ) (front : ℕ → ℕ → V →ₗ[ℝ] ℝ)
    (source : ℕ → V) (rear : ℕ → ℕ → V →ₗ[ℝ] V)
    (D : V →ₗ[ℝ] V) (x : ℕ → V)
    (hv : ∀ k < n, value k = value (k+1) + front k 0 (D (source k)))
    (hf : ∀ k < n, ∀ i < k, ∀ y,
      front i (k-1-i) y =
        front i (k-i) y + front k 0 (D (rear i (k-1-i) y)))
    (hx : ∀ k < n, x k = D (source k + ∑ i ∈ range k, rear i (k-1-i) (x i))) :
    value 0 = value n + ∑ i ∈ range n, front i (n-1-i) (x i) := by
  induction n with
  | zero => rw [range_zero,sum_empty,add_zero]
  | succ n ih =>
    have hl (j : ℕ) (hj : j < n) := Nat.lt_succ_of_lt hj
    rw [ih (fun j hj => hv j (hl j hj)) (fun j hj => hf j (hl j hj))
      (fun j hj => hx j (hl j hj)),hv n (Nat.lt_succ_self _)]
    have he := sum_congr (rfl : range n = range n)
      (fun i hi => hf n (Nat.lt_succ_self n) i (mem_range.mp hi) (x i))
    rw [he,sum_add_distrib,sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,
      hx n (Nat.lt_succ_self n),map_add,map_add,map_sum,map_sum]
    abel

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
