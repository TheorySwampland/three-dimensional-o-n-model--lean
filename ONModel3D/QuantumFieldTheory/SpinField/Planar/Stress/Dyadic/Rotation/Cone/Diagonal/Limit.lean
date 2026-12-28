module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Slice.Definition
import Mathlib.Analysis.Normed.Operator.Completeness

/-! # A single bounded functional realizing all the diagonal transfer moments -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Filter
open scoped Topology

theorem exists_moment_limit (B : ℝ) (_hB : 0 ≤ B)
    (V : ℕ → C(UnitInterval, ℂ) →L[ℂ] ℂ) (hV : ∀ n, ‖V n‖ ≤ B)
    (f : ℕ → ℂ) (hf : ∀ n, Tendsto (fun N => V N (monomial n)) atTop (𝓝 (f n))) :
    ∃ φ : C(UnitInterval, ℂ) →L[ℂ] ℂ, ‖φ‖ ≤ B ∧ ∀ n, φ (monomial n) = f n := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let F : ℕ → C(UnitInterval, ℂ) → ℂ := fun n => V n
  have hc := ContinuousLinearMap.isCompact_image_coe_closedBall
    (0 : C(UnitInterval, ℂ) →L[ℂ] ℂ) B
  obtain ⟨_, ⟨φ, hφ, rfl⟩, he⟩ := hc.ultrafilter_le_nhds' (U.map F)
    (show ∀ᶠ n in (U : Filter ℕ), F n ∈ _ from .of_forall fun n =>
      ⟨V n, by simpa only [Metric.mem_closedBall, dist_zero_right] using hV n, rfl⟩)
  rw [Metric.mem_closedBall, dist_zero_right] at hφ
  have ht : Tendsto F (U : Filter ℕ) (𝓝 ⇑φ) := he
  exact ⟨φ, hφ, fun n => tendsto_nhds_unique (tendsto_pi_nhds.mp ht (monomial n))
    ((hf n).mono_left (Ultrafilter.of_le _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
