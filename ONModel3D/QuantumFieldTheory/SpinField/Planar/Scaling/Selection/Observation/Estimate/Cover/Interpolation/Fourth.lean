module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Step
import Mathlib.Tactic.Linarith

/-! The fourth-order bound on the smooth extension reduces to the
physical difference bound at one site and the forward step identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Ward.Cubic (poly Regular)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

theorem fourth :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Spacing} {M : ℕ} {f : Site → ℝ} {B D : ℝ},
      a.val ≤ 1 → 9 ≤ M → (∀ y ∉ box (M-9), f y = 0) → Regular a B 4 f → 0 ≤ D →
      (∀ z i p, ‖p-point a z‖ ≤ 5*a.val → ∀ k ≤ 4,
        ‖iteratedFDeriv ℝ k (fun x => poly a f (z+axisStep i) x - poly a f z x) p‖ ≤
          D*a.val^(4-k)) →
      ∀ k ≤ 4, ∀ p, ‖iteratedFDeriv ℝ k (extend a M f) p‖ ≤ C * (B+D) := by
  obtain ⟨L,hL,hl⟩ := single
  obtain ⟨T,hT,ht⟩ := bound 4
  refine ⟨T * (L+3),by positivity,?_⟩
  intro a M f B D ha hM hf hR hD he k hk p
  have hB := hR.nonneg
  have ho := edge a hM hf
  have hh := Ward.Cubic.smooth a f
  rw [mul_assoc]
  refine ht ha (by omega) (by positivity) hh ho ?_ ?_ k hk p
  · intro z q hq i hi
    refine (hl ha hR z q (by linarith only [hq,show 0 < a.val from a.property]) i hi).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right (by norm_num)) (le_add_of_nonneg_right hD)
      hB (by positivity)
  intro z w q hw hq i hi
  refine (adjacent a _ D hh hD he z w q hw hq i hi).trans (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg a.property.le _))
  exact mul_le_mul (le_add_of_nonneg_left hL.le) (le_add_of_nonneg_left hB) hD (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
