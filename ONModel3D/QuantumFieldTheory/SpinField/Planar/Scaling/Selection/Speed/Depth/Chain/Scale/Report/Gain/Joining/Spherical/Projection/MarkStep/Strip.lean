module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Unit.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Wall

/-! Expand the removed projector, applying the transfer matrix to the outer readings first. -/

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


variable {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ : ℝ}

theorem strip (p : Grade.Sample l b η C A Δ) (he : F.ends = b.ends) (z : Arm.Anchor U)
    (ρ t : Spacing) (w : Atlas.Space) (X Y : Mark.Space ℝ) :
    p.L (X * Y) = p.L (Mixed.project b p.L p.D w z.pole (z.center,ρ) X * Y) +
      ∑ i : κ, (p.D (fun k : κ => ∑ j, (F.ends.left k j * correction F t p.δ j) *
        p.L (X * Mark.word ℝ ((image z ρ t (F.ends.outer j)).place w)))) i *
        ∑ j, (F.ends.right i j * factor F t p.δ j) *
          p.L (Y * Mark.word ℝ ((image z ρ t (F.ends.inner j)).place w)) := by
  rw [Mixed.project,sub_mul,map_sub,← sub_eq_iff_eq_add]
  apply congrArg (p.L (X*Y) - ·)
  rw [Mixed.strips,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Book.apply_entry,smul_mul_assoc,map_smul,smul_eq_mul]
  refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
  · rw [Function.comp_apply,mul_comm _ X,MarkStep.Unit.rear p he z ρ t]
  rw [Function.comp_apply,mul_comm _ Y,MarkStep.Unit.front p he z ρ t]

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
