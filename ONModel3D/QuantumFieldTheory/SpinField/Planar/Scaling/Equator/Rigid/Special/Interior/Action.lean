module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Excise

/-! # Orthogonal covariance of the ball reading

Remove the centre before normalizing the windows. Packet covariance
then extends by continuity to the full interior subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory Filter QFTInfra.Foundation Stress
open Selection.Letter.Packet.Field.Radial
open Stress.Shear.Net
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within regionSpace regionSpace_mono raw_mem)

open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Equator.Rigid (normalizedLaw)
open Shear.Net.Window (raw Atom)

variable {Q : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

theorem read_turn (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) M W)
    {B : Tensor} (hB : B.transpose * B = 1) (R : Spacing) (X : interior Q 0 R) :
    read s R (turn s hw hB X.val) =
      Stress.Insertion.Radial.spatial (magneticExtension (normalizedKernel Q)) Δ B
        (inward s 0 R X) := by
  let U := {y | Critical.Interaction.radius y < R.val}
  have hx : X.val ∈ regionSpace s.regular.products (U \ {0}) := by
    rw [← excise s]
    exact (region_ball s R).mp X.property
  rw [← read_ball]
  refine region_linear s ((read s R).comp (turn s hw hB).toContinuousLinearMap)
    ((Stress.Insertion.Radial.spatial (magneticExtension (normalizedKernel Q)) Δ B).comp
      (read s R)) ?_ hx
  intro a ha
  let b := a.map (Window.unitTest Δ R 0)
  have hb : Window.Interior b := by
    refine Window.unit_interior Δ a fun i =>
      ⟨(ha i).1,fun hi => ((ha i).2 hi).2 rfl,fun y hy => ?_⟩
    rw [sub_zero]
    exact ((ha i).2 hy).1
  have he : b.place Δ R 0 = a := Window.unplace Δ R 0 a
  rw [← he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap,turn_place,
    read_atom s R (⟨b.map (twist hB),twist_interior hB hb⟩ : Atom),
    read_atom s R (⟨b,hb⟩ : Atom)]
  exact (packet_turn s hB hb).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
