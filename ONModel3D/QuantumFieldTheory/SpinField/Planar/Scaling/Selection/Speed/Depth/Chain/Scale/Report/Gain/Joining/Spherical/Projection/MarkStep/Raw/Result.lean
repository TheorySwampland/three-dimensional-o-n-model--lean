module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Raw.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Raw.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Wall

/-! Split a mixed strip against a fixed exterior with the same unprojected kernel throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch.Cut.Raw

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {g f O : Graph}
    {U w : Atlas.Space} {t ρ α : Spacing} {K : ℝ} {n : ℕ}

variable {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ : ℝ}

theorem strip (p : Grade.Raw l b η C A Δ) (he : F.ends = b.ends) (z : Arm.Anchor U)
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
  · rw [Function.comp_apply,mul_comm _ X,MarkStep.Unit.Raw.rear p he z ρ t]
  rw [Function.comp_apply,mul_comm _ Y,MarkStep.Unit.Raw.front p he z ρ t]

def Identity (p : Grade.Raw l b η C A Δ) (M : Model F) (z : Arm.Anchor U)
    (t α ρ : Spacing) (n : ℕ) (g O : Graph) : Prop :=
  let V := fun h : Graph => h.value (Graph.chosen M.guard F.ratio.val h) b p.L p.D F
  let Y := fun h : Graph => h.value z.pole b p.L p.D F
  let G := fun m => Arm.grow U z α m g
  V (union (G n) O) = V (union (G (n+1)) O) +
    ∑ i : κ, (p.D (fun k : κ => ∑ j, (F.ends.left k j * correction F t p.δ j) *
      Y (union (G n) (image z ρ t (F.ends.outer j))))) i *
      ∑ j, (F.ends.right i j * factor F t p.δ j) *
        V (union (image z ρ t (F.ends.inner j)) O)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch.Cut.Raw

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch.Raw

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {g f O : Graph}
    {U w : Atlas.Space} {t ρ α : Spacing} {K : ℝ} {n : ℕ}

variable {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ : ℝ}

theorem mark_step (p : Grade.Raw l b η C A Δ) (he : F.ends = b.ends)
    (z : Arm.Anchor U) (h : Cut.Setup M K t α ρ n U g O) :
    Cut.Raw.Identity p M z t α ρ n g O := by
  obtain ⟨w,a⟩ := h.chart z
  simp only [Cut.Raw.Identity,Cut.Raw.joint p h a (Nat.le_succ n),
    Cut.Raw.joint p h a (le_refl (n+1)),Cut.Setup.project b p.L p.D h a,
    Cut.Raw.send p h a,Cut.Raw.receive p h a]
  exact Cut.Raw.strip p he z ρ t w _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch.Raw
end
