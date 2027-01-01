module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Wrap

/-! Factorization and restriction of a joint chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {g f O : Graph}
    {U w : Atlas.Space} {t ρ α : Spacing} {K : ℝ} {n : ℕ}

namespace Cut

variable (b : Book κ) (L : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ))

theorem factorize (hf : Fit F) (hg : Packed M g) (hh : Packed M f)
    (hs : Separated M g f) (hw : ‖w‖ = 1) (h₁ : OpenAt M w g) (h₂ : OpenAt M w f) :
    (union g f).state w b L D F = g.state w b L D F * f.state w b L D F := by
  refine product b L D hf (legal hf hg hw h₁) (legal hf hh hw h₂)
    (legal hf (hg.union hh hs) hw (combine h₁ h₂)) ?_
  intro i j
  have he : (union g f).Separate M.guard F.ratio.val (left g f i) (right g f j) := by
    erw [Graph.Separate,pool_final (pair g f) false i,pool_final (pair g f) true j,
      pool_point (pair g f) false i,pool_point (pair g f) true j]
    exact hs i j
  have hv := he.place (combine h₁ h₂) (guard hf M) hf.one F.ratio_ge hw
  erw [pool_place (pair g f) w false i,pool_place (pair g f) w true j] at hv
  exact hv

omit [Fintype κ] in
theorem unpack (h : OpenAt M w (union g f)) : OpenAt M w g ∧ OpenAt M w f := by
  constructor
  · intro i
    have hi := h (left g f i)
    erw [pool_point (pair g f) false i,pool_final (pair g f) false i] at hi
    exact hi
  intro i
  have hi := h (right g f i)
  erw [pool_point (pair g f) true i,pool_final (pair g f) true i] at hi
  exact hi

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
