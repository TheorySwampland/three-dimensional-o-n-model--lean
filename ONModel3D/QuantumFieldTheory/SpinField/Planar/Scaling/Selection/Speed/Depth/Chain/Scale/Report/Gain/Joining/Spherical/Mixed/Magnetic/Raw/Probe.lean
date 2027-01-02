module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Mirrored

/-! A linear exterior probe which respects all magnetic tests can be passed through reflection. Neither the graph nor the probe needs a supplementary support condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Network Network.Flow Network.Flow.Mark
open Calibration.Symmetry.Cube (spatial spatial_cancel Spatial Coherent)
open Mixed.Terminal (Same)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {b : Book κ} {η : Wide} {C A Δ : ℝ}

theorem same_spatial (p : Grade.Raw t b η C A Δ) (s : Spatial)
    {x y : Space ℝ} (h : Same p.L x y) : Same p.L (spatial s x) (spatial s y) := by
  have hl : ∀ z, p.L (spatial s z) = p.L z :=
    Calibration.Symmetry.Cube.Raw.law_turn s p.exchangeable p.conformal
  intro a
  have he := h (spatial s⁻¹ a)
  rw [← hl _,← hl (spatial s⁻¹ a * y),map_mul (spatial s),map_mul (spatial s),spatial_cancel] at he
  exact he

theorem probe_mirror (he : F.ends = b.ends) (hc : Coherent b)
    (p : Grade.Raw t b η C A Δ) (w : Atlas.Space) (Z : Space ℝ →ₗ[ℝ] ℝ)
    (hZ : ∀ x y, Same p.L x y → Z x = Z y) :
    ∃ Z' : Space ℝ →ₗ[ℝ] ℝ, (∀ x y, Same p.L x y → Z' x = Z' y) ∧
      ∀ g : Graph, Z (g.mirror.state w b p.L p.D F) = Z' (g.state (Atlas.flip w) b p.L p.D F) := by
  refine ⟨Z.comp (spatial Reflection.axis).toLinearMap,fun _ _ h =>
    hZ _ _ (same_spatial p _ h),?_⟩
  intro g
  have hh := state_mirror he hc p (Atlas.flip w) g
  rw [Atlas.flip_twice] at hh
  exact congrArg Z hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end
