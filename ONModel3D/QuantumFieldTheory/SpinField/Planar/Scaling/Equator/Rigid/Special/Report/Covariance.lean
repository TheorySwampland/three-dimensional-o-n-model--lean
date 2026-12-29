module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Frame

/-! Orthogonal covariance of the actual finite-width continuum
tensor. The public orientation moves in the same probability integral
as the magnetic signal and all its translation and rotation scores. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation Stress
open QFTInfra.Field.CorrelationFunction
open Selection.Letter.Packet.Field.Radial
open Stress.Shear.Net.Law
open Stress.Fixed.Construction.Mesh

variable {Q : FieldLaw 2} {Δ : ℝ} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) N J)
    (hd : Scales (normalizedLaw Q) Δ)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {M : ℝ} (hM : 1 ≤ M) (a : Spacing)

include hd hM in
theorem tensor_turn (O : Tensor) (hO : O.transpose * O = 1) (i j : Fin 3) :
    let X := tensor (normalizedLaw Q) W H k hk M Δ a 0
    Interior.turn s hw hO (X i j) = Parity.rotate O X i j := by
  intro X
  let D := Sensor.table W H k hk M Δ a 0
  let P := (Grid.Net.law H).toMeasure
  let t := Sensor.intensity k a
  have he := Sensor.design W H k hk a 0 hM s.regular hw hd
  let L := strain he s.regular P t
  have hθ := motion_preserving 0 O hO s.regular hw
  obtain ⟨_,h₁⟩ := he.affine_plan (Grid.entry i j)
  obtain ⟨_,h₂⟩ := he.affine_plan (O * Grid.entry i j * O.transpose)
  have ht (z : Grid.Net.Public H) (ω : Field 2) :
      (D z).rootRead (normalizedLaw Q) M (affine D (Grid.entry i j) z) (motion 0 O hO ω) =
        (D (Channel.act hO H z)).rootRead (normalizedLaw Q) M
          (affine D (O * Grid.entry i j * O.transpose) (Channel.act hO H z)) ω :=
    root_frame (T := D z) (U := D (Channel.act hO H z))
      hO rfl (Channel.pos hO W H k hk M Δ a z) hθ
      (Channel.signal hO W H k hk M Δ a z) (Channel.velocity hO W H k hk M Δ a z)
      (he.valid z) (he.valid (Channel.act hO H z)) (Grid.entry i j) M ω
  have hr : Interior.turn s hw hO (X i j) = L (O * Grid.entry i j * O.transpose) :=
    plan_map h₁ h₂ s.regular (Channel.preserving hO H) hθ ht t
  rw [hr,entry_turn hO]
  simp only [map_sum,map_smul,Parity.rotate]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
