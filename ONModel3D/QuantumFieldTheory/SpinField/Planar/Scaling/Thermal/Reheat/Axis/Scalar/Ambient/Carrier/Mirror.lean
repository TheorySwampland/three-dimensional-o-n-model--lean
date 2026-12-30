module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Turn

/-! The sharp magnetic readings are even and the full reflected word has reversed time increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier

open Critical Filter MeasureTheory QFTInfra.Foundation
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero measurable_move)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open Reheat.Axis.Surface.Lift (Cut Steps Wick Positive act observe observeNeg)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.Probe (Traces)
open NonGaussian.Charge.Truncation (clip)
open Critical.Rotation (Plane)

variable (hS : IsRawField S) (hQ : Q ∈ family S)

def reverse (hS : IsRawField S) (hQ : Q ∈ family S) : Lp ℂ 2 Q.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 Q.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (mirror_preserving hS hQ)

theorem reverse_ae (x : Lp ℂ 2 Q.toMeasure) :
    ⇑(reverse hS hQ x) =ᵐ[Q.toMeasure] x ∘ zeroMirror :=
  Lp.coeFn_compMeasurePreserving _ _

theorem reverse_leg (hm : RepresentsMoments Q M) (i : Fin 2)
    (n : ℕ) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    reverse hS hQ (Margin.Color.fieldLeg hm i (slabTest n hf hc)) =
      Margin.Color.fieldLeg hm i (slabTest n hf hc) := by
  apply Lp.ext
  have he := Margin.Color.fieldLeg_apply hm i (slabTest n hf hc)
  filter_upwards [reverse_ae hS hQ (Margin.Color.fieldLeg hm i (slabTest n hf hc)),
    (mirror_preserving hS hQ).quasiMeasurePreserving.ae_eq_comp he,he] with w h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp only [Function.comp_apply,zeroMirror_component,slab_mirror]

theorem reverse_trace (T : Traces hm) (i : Fin 2) (n : ℕ) (y : Plane) :
    reverse hS hQ (T.vector i n y).val = (T.vector i n y).val := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (((reverse hS hQ).continuous.tendsto _).comp (T.limit i n y)) (T.limit i n y)
  exact .of_forall fun m => reverse_leg hS hQ hm i m _ _

include hS hQ

theorem read_mirror (T : Traces hm) (i : Fin 2) (n : ℕ) (y : Plane) :
    (T.read i n y ∘ zeroMirror) =ᵐ[Q.toMeasure] T.read i n y := by
  have he := T.real i n y
  have hv := reverse_ae hS hQ (T.vector i n y).val
  rw [reverse_trace] at hv
  filter_upwards [hv,(mirror_preserving hS hQ).quasiMeasurePreserving.ae_eq_comp he,he]
    with w h₁ h₂ h₃
  exact Complex.ofReal_injective ((h₂.symm.trans h₁.symm).trans h₃)

theorem observe_turn (T : Traces hm) (l : Steps) (s : ℝ) :
    (observe T l s ∘ zeroMirror) =ᵐ[Q.toMeasure] observeNeg T l (-s) := by
  induction l generalizing s with
  | nil => exact .rfl
  | cons z l ih =>
    obtain ⟨t,k⟩ := z
    let b := k.letter
    have he := (Surface.stationary hS hQ (Pi.single 0 (-(s+t)))).quasiMeasurePreserving.ae_eq_comp
      (read_mirror hS hQ T b.color b.level b.point.2)
    filter_upwards [ih (s+t),he] with w h₁ h₂
    change observe T ((t,k)::l) s (zeroMirror w) = _
    rw [observe,observeNeg,Divergence.Slice.move_mirror,show -s-t = -(s+t) by ring]
    exact congrArg₂ (· * ·) (congrArg (clip k.c) h₂) h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier
end
