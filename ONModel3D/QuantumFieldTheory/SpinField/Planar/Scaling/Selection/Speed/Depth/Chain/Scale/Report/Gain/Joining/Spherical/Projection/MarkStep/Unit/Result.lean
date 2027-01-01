module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Unit.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Entry

/-! The two endpoint readings, with the outgoing correction and incoming factor in the actual dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Unit

open Finset Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical
open Mixed.Terminal (Same law_single)
open Registration
open Registration.Arm (Anchor)

variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ}
    {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ : ℝ}
    {U : Atlas.Space}


theorem front (p : Grade.Sample l b η C A Δ) (he : F.ends = b.ends)
    (z : Anchor U) (ρ t : Spacing) (w : Atlas.Space) (Y : Space ℝ) (i : κ) :
    p.L (Y * Mixed.lift ℝ z.pole w (b.front ℝ (z.center,ρ) i)) =
      ∑ j, (F.ends.right i j * Patch.factor F t p.δ j) *
        p.L (Y * word ℝ ((Patch.image z ρ t (F.ends.inner j)).place w)) := by
  rw [Book.front_eq,← he,map_sum,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,mul_smul_comm,map_smul,(pattern p z F.ends.unit ρ t w _ Y),
    mul_smul_comm,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  rfl

theorem rear (p : Grade.Sample l b η C A Δ) (he : F.ends = b.ends)
    (z : Anchor U) (ρ t : Spacing) (w : Atlas.Space) (Y : Space ℝ) (i : κ) :
    p.L (Y * Mixed.lift ℝ z.pole w (b.rear ℝ (z.center,ρ) i)) =
      ∑ j, (F.ends.left i j * Patch.correction F t p.δ j) *
        p.L (Y * word ℝ ((Patch.image z ρ t (F.ends.outer j)).place w)) := by
  rw [Book.rear_eq,← he,map_sum,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,mul_smul_comm,map_smul,(pattern p z F.ends.unit ρ t w _ Y),
    mul_smul_comm,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Unit
end
