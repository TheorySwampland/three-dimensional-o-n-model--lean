module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Limit
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The recursion of an expansion on a window centered at zero. The
kernels are indexed by the end of a jump and its length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple

open Finset

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Kernels between two natural levels, read from the centered window. -/
@[expose] noncomputable def centered (K : ℕ) (N : ℕ → ℕ → E →ₗ[ℝ] G) (z : ℤ) (l : ℕ) : E →L[ℝ] G :=
  (N ((z+K).toNat-1-l) (z+K).toNat).toContinuousLinearMap

theorem centered_sum (K : ℕ) (N : ℕ → ℕ → E →ₗ[ℝ] G) (a : ℕ → E) (z : ℤ) :
    ∑ l ∈ range (z+K).toNat, centered K N z l (a (z-1-l+K).toNat) =
      ∑ i ∈ range (z+K).toNat, N i (z+K).toNat (a i) := by
  rw [← sum_range_reflect (fun i => N i (z+K).toNat (a i))]
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_range.mp hl
  rw [show (z-1-(l:ℤ)+K).toNat = (z+K).toNat-1-l by omega]
  rfl

theorem solve_residual {σ : Type*} (K : σ → ℕ) (M : σ → ℕ → ℕ → E →ₗ[ℝ] E) (b : σ → ℕ → ℕ → E)
    (s : σ) (z : ℤ) :
    Recursion.residual K (fun s => centered (K s) (M s)) (fun s z => solve (M s) (b s) (z+K s).toNat) s z =
      ∑ i ∈ range ((z+K s).toNat+1), b s i (z+K s).toNat := by
  rw [Recursion.residual,centered_sum (K s) (M s) (solve (M s) (b s)) z]
  exact sub_eq_of_eq_add ((solve_eq _ _ _).trans (add_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple
