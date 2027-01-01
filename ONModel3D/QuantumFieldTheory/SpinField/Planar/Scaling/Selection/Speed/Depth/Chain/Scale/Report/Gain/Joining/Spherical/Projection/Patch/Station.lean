module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Cap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the same scalar reading at every intermediate cutoff of
one rod. The cap is centered on the cell while the reading is in
the chart of its face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {s r : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


variable {u : I → Space} {x : I} {H : ℝ}

structure Station (M : Model F) (u : I → Space) (x : I) (H : ℝ) where
  read : Graph → ℝ
  measurable : Measurable read
  nonneg : 0 ≤ H
  bound : ∀ {g : Graph} {r : ℝ}, M.Valid u r {x} g → 0 < r →
    M.guard*(M.radius*r) ≤ 1/8 → |read g| ≤ H*M.price r g

theorem cap (h : M.Valid u s {x} g) : g.Cap F.ratio.val (M.radius*s) (u x) := by
  intro i
  have he := Arm.old h i
  have hp := (g.final_pos F.ratio_ge i).le
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans M.guard_pos) hp)).trans he,
    (le_mul_of_one_le_left hp M.guard_pos).trans ((le_add_of_nonneg_left dist_nonneg).trans he)⟩

namespace Station

variable (o : Station M u x H) (d : Arm.Rod M K s n)
    (hh : M.guard*(M.radius*(32*(F.ratio.val^n*s))) ≤ 1/8)

def atLevel (i : Fin n) : Local M u x (Arm.level F s i.val) H where
  read := o.read
  measurable := o.measurable
  nonneg := o.nonneg
  bound _ he := o.bound he (mul_pos (by norm_num) (d.positive i)) ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (d.below i) (by norm_num))
      M.radius_pos.le) (zero_le_one.trans M.guard_pos)).trans hh)

end Station

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
