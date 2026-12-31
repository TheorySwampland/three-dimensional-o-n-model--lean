module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Tuple

/-! Form the product of normal functionals on different
measurable spaces, including an empty family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Function

variable {n : ℕ} {α : Fin n → Type} [∀ i, MeasurableSpace (α i)] (a : ∀ i, α i)

def diagonal (x : Fin n → ∀ i, α i) (i : Fin n) := x i i

theorem measurable_diagonal : Measurable (diagonal (α := α)) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).comp (measurable_pi_apply i)

def fill (i : Fin n) : N (α i) →L[ℝ] N (∀ j, α j) :=
  N.reindex (update a i) (measurable_update a)

def tensor : ContinuousMultilinearMap ℝ (fun i => N (α i)) (N (∀ i, α i)) :=
  (N.reindex diagonal measurable_diagonal).compContinuousMultilinearMap
    ((N.tensor (∀ i, α i) n).compContinuousLinearMap (fill a))

theorem tensor_bound : ‖tensor a‖ ≤ 1 := by
  have hh : ∏ i, ‖fill a i‖ ≤ 1 :=
    prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => N.norm_reindex_le _ _
  have ht := ((N.tensor (∀ i, α i) n).norm_compContinuousLinearMap_le (fill a)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hh).trans (N.norm_tensor_le _ _))
  exact ((N.reindex diagonal measurable_diagonal).norm_compContinuousMultilinearMap_le
    ((N.tensor (∀ i, α i) n).compContinuousLinearMap (fill a))).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ht).trans (N.norm_reindex_le _ _))

theorem tensor_dirac (x : ∀ i, α i) :
    tensor a (fun i => N.dirac (x i)) = N.dirac x := by
  change N.reindex diagonal measurable_diagonal
    (N.tensor (∀ i, α i) n (fun i => fill a i (N.dirac (x i)))) = _
  simp only [fill,N.reindex_dirac,N.tensor_dirac]
  exact congrArg N.dirac (funext fun i => update_self i (x i) a)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
