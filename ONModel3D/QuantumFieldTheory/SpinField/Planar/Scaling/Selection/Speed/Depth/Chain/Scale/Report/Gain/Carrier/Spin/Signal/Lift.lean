module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Lift.Read

/-! The limiting hidden template is the adjoint of the actual
field lift applied to the distributed template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Critical MeasureTheory Reference Stress Finset
open Selection.Letter.Packet Selection.Letter.Packet.Field
open Selection.Meet Selection.Meet.Reading
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent width_extent)
open Equator.Rigid (normalizedLaw normalizedKernel)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {μ Q : FieldLaw 2} {m : ℕ} {Δ a : ℝ} {q : Letters A}
    {J : Channel (width m) A} {W : Reader A} {H : Field 2 → ℝ} {F : Hilbert q}

open Selection.Network.Height.Window (readings ambient ambient_ae)
open Selection.Letter.Packet.Field.Plane (lift lift_eq chamber)
open ContinuousLinearMap (adjoint adjoint_inner_right)

variable (v : Model Q Δ m A) {R : Spacing}

def conditional : readings (chamber 0 R) →ₗ[ℝ] Hilbert v.q :=
  (adjoint (Plane.lift v)).toLinearMap.comp (ambient Q _)

theorem reports_conditional (X : readings (chamber 0 R)) :
    Reports (normalizedLaw Q) v.W (conditional v X) X.val := by
  intro S x
  let f (y : ↥S → A) : ℝ := if x = y then 1 else 0
  have he : (Hilbert.tests v.q).expand S f = (Hilbert.tests v.q).word S x := by
    simp [Tests.expand,f,ite_smul]
  have hh := Plane.lift_eq v S f
  rw [he] at hh
  have hw (ω : Field 2) : Low.value v.W S f ω = probability v.W S x ω := by
    simp [Low.value,f,ite_mul]
  change ⟪_,adjoint (Plane.lift v) (ambient Q _ X)⟫ = _
  rw [adjoint_inner_right,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hh,ambient_ae Q X] with ω hω hX
  rw [hω,hX,hw,Real.inner_apply,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
