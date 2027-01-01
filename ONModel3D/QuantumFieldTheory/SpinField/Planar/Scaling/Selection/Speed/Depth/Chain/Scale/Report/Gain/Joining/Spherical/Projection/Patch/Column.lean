module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Ready
import Mathlib.Tactic.Positivity

/-! Represent the inner template column by spherical graph measures.
The coefficients of each word include its magnetic unit correction. -/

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
    {s : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


variable [Fintype κ]

def columnCost (M : Model F) (t : Spacing) (K C : ℝ) :=
  ∑ i : κ, ∑ j, ‖F.ends.right i j‖ * (C * cost M t K (F.ends.inner j))

omit [Fintype κ] in
theorem cost_pos (M : Model F) (t : Spacing) (K : ℝ) (d : Flow.Pattern) :
    0 < cost M t K d := mul_pos (pow_pos M.cost_pos _) (exp_pos _)

theorem column_nonneg (M : Model F) (t : Spacing) (K : ℝ) (hc : 0 ≤ C) :
    0 ≤ columnCost M t K C :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg hc (cost_pos ..).le)

namespace Ready

variable {u : I → Space} {x : I}
    (h : Ready M K t) (e : UnitAt F K s ρ) (p : Anchor (u x))
    (f : Fin F.ends.count → ℝ)

def column : (κ → ℝ) →L[ℝ] M.support u s {x} :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).smulRight
    (∑ j, F.ends.right i j • f j • M.atom (sample h e p j))

theorem column_apply (v : κ → ℝ) :
    column h e p f v = ∑ i, v i • ∑ j, F.ends.right i j • f j • M.atom (sample h e p j) := by
  rw [column,_root_.sum_apply]
  rfl

theorem column_bound (hc : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) :
    ‖column h e p f‖ ≤ columnCost M t K C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (column_nonneg M t K hc) fun v => ?_
  rw [column_apply,columnCost,mul_comm,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  refine mul_le_mul (norm_le_pi_norm v i) ((norm_sum_le _ _).trans ?_)
    (norm_nonneg _) (norm_nonneg _)
  refine sum_le_sum fun j _ => ?_
  rw [norm_smul,norm_smul]
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul (hf j) ?_ (norm_nonneg _) hc) (norm_nonneg _)
  rw [Model.atom,norm_smul_of_nonneg (M.price_pos _ _).le]
  exact (mul_le_of_le_one_right (M.price_pos _ _).le (N.norm_dirac_le _)).trans (price h e p j)

end Ready

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
