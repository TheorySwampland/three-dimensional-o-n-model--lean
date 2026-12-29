module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Pulse
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases

/-! The energy-plane coordinates of a spacetime test use the same
Lebesgue measure and the same support as the joint field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading

open MeasureTheory Set Critical QFTInfra.Foundation
open NonGaussian.Harmonic.Spectrum (place place_time)
open Critical.Rotation (Plane)
open Turn (Event)
open scoped ContDiff

theorem place_tail (t : ℝ) (y : Plane) (i : Fin 2) : place t y i.succ = y i := by
  have he : (0 : Fin 3).succAbove i = i.succ := by simp
  rw [← he,place,Pi.add_apply,Pi.smul_apply,
    ConstructiveQFT.Model.Ising3D.ScalingLimit.coordinatePacketTransverse_at_axis]
  simp [Rotation.axis]

def event : Point 2 ≃L[ℝ] Event :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0,WithLp.toLp 2 (Boundary.tail x))
      invFun := fun p => place p.1 p.2
      left_inv := fun x => by
        funext i
        exact Fin.cases (place_time _ _) (fun j => place_tail _ _ j) i
      right_inv := fun p => by
        refine Prod.ext (place_time _ _) ?_
        ext i
        exact place_tail _ _ i
      map_add' := fun x y => by
        refine Prod.ext rfl ?_
        ext i
        rfl
      map_smul' := fun c x => by
        refine Prod.ext rfl ?_
        ext i
        rfl }

theorem event_apply (x : Point 2) : event x = (x 0,WithLp.toLp 2 (Boundary.tail x)) := rfl

theorem event_preserving : MeasurePreserving event volume volume := by
  change MeasurePreserving ((Prod.map (id : ℝ → ℝ) (WithLp.toLp 2)) ∘
    (fun x : Point 2 => (x 0,Boundary.tail x))) volume volume
  exact ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))).comp
    Boundary.split_volume

variable {f : Event → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)

def test (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : RealTest :=
  (hc.comp_homeomorph event.toHomeomorph).toSchwartzMap (hf.comp event.contDiff)

theorem test_apply (x : Point 2) : test hf hc x = f (event x) := rfl

theorem test_inside {U : Set Event} (h : tsupport f ⊆ U) :
    Projection.Inside (event ⁻¹' U) (test hf hc) := by
  refine ⟨hc.comp_homeomorph event.toHomeomorph,?_⟩
  change tsupport (f ∘ event.toHomeomorph) ⊆ _
  rw [tsupport_comp_eq_preimage]
  exact preimage_mono h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading
end
