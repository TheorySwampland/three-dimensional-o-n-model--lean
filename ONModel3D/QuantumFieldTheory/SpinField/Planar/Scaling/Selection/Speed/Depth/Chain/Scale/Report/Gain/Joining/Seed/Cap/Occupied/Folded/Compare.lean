module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Localized

/-! Reduce each exchange of measured outputs to a comparison on two fixed exterior graphs. The two exterior measures may have different supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open Network Network.Flow
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Spherical.Projection.Registration.Model F}
    {r K : ℝ} {f : Graph × Graph → ℝ} {P Q : Graph → Prop}


set_option maxHeartbeats 450000

theorem compare_supported {a : Space M r} (ha : Localized M r P a)
    (φ ψ : Space M r →ₗ[ℝ] ℝ)
    (hφ : Tested (fun v => φ (project M r v))) (hψ : Tested (fun v => ψ (project M r v)))
    (h : ∀ g, P g → φ (project M r (M.raw r g)) = ψ (project M r (M.raw r g))) :
    φ a = ψ a := by
  obtain ⟨u,hu,he⟩ := ha
  rw [← he]
  exact Carried.exchange hu M r hφ hψ h

namespace Weight

variable (h : Weight M r K f) {a b : Space M r}

theorem compare_first (ha : Localized M r P a) (hb : Localized M r Q b)
    (x y : Space M r)
    (he : ∀ g, P g → ∀ t, Q t →
      h.pair (x * project M r (M.raw r g)) (project M r (M.raw r t)) =
      h.pair (y * project M r (M.raw r g)) (project M r (M.raw r t))) :
    h.pair (x*a) b = h.pair (y*a) b := by
  refine compare_supported hb (h.pair (x*a)) (h.pair (y*a)) (h.second _) (h.second _) ?_
  intro t ht
  let φ := h.pair.flip (project M r (M.raw r t))
  exact compare_supported ha (φ.comp (LinearMap.mul ℝ _ x)) (φ.comp (LinearMap.mul ℝ _ y))
    (factor (φ := φ) (h.first (project M r (M.raw r t))) x) (factor (φ := φ) (h.first (project M r (M.raw r t))) y)
      (fun g hg => he g hg t ht)

theorem compare_second (ha : Localized M r P a) (hb : Localized M r Q b)
    (x y : Space M r)
    (he : ∀ g, P g → ∀ t, Q t →
      h.pair (project M r (M.raw r g)) (x * project M r (M.raw r t)) =
      h.pair (project M r (M.raw r g)) (y * project M r (M.raw r t))) :
    h.pair a (x*b) = h.pair a (y*b) := by
  refine compare_supported ha (h.pair.flip (x*b)) (h.pair.flip (y*b)) (h.first _) (h.first _) ?_
  intro g hg
  let φ := h.pair (project M r (M.raw r g))
  exact compare_supported hb (φ.comp (LinearMap.mul ℝ _ x)) (φ.comp (LinearMap.mul ℝ _ y))
    (factor (φ := φ) (h.second (project M r (M.raw r g))) x) (factor (φ := φ) (h.second (project M r (M.raw r g))) y) (he g hg)

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
