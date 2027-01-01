module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Bilinear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Measured

/-! The constant coefficient of a disjoint pair is exactly the joint physical integral, including both private draws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis

open Critical Filter Finset Real MeasureTheory NonGaussian WordJet PowerSeries
open TreeJet
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (combine one child grouped)
open Chain.Scale.Report.Gain.Carrier (reader)
open UniqueCFT.Report (Law)
open Meet.Mixing.Private (observe)
open Survey (axis)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {ν : ProbabilityMeasure Ω} {S : Finset Site} {L m D : ℕ}
    {P : Sensor A 0 L} {Q : Sensor A 0 (combine m L)}
    {K : Reference.Channel (width m) A} {x : Site}

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem zero_pair {F : Model (↥S → A)} (hF : Measured P ν F)
    {Y : Kernel (↥S → A) I} {T : Kernel (↥S → A) J}
    {U V : Set Site} (hY : Y.Uses U) (hT : T.Uses V) (hd : Disjoint U V)
    (f : I → Direction) (g : J → Direction) :
    coeff 0 (paired F Y T f g) =
      ∫ σ, Y.value P (fun i => coeff 0 (f i)) σ * T.value P (fun i => coeff 0 (g i)) σ
        ∂ν.toMeasure := by
  rw [Kernel.joint_mass P F hF hY hT hd]
  simp only [paired,Model.law,Model.mass,Model.base,TreeJet.report,Pi.mul_apply,
    coeff_zero_eq_constantCoeff_apply,map_sum,map_mul,constantCoeff_C]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis
end
