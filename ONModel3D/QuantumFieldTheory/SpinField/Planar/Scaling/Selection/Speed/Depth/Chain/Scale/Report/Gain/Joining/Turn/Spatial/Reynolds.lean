module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Preimage
import Mathlib.Tactic.Positivity

/-! Average a right inverse of the full low projection. The resulting section intertwines all signed rotations with a fixed norm cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Critical Reference
set_option maxRecDepth 4096
open Selection.Network Selection.Network.Flow
open Selection.Network.Eliminate (low Label averaged realize bandTurn bandTurn_apply bandTurn_mul)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed sector action action_flow action_starProjection)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand)
open scoped RealInnerProductSpace Classical

namespace Price

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
local notation "L" => low Q Δ p
local notation "Z" => sector sp.system sp.orthogonal p
local notation "turn" => bandTurn sp.system sp.orthogonal

open Finset

def symmetrize (T : L →L[ℝ] κ → ℝ) : L →L[ℝ] κ → ℝ :=
  (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3,
    (rotate sp e g).comp (T.comp (turn g⁻¹))

theorem symmetrize_apply (T : L →L[ℝ] κ → ℝ) (x : L) :
    symmetrize sp e T x = (Fintype.card Group3:ℝ)⁻¹ •
      ∑ g : Group3, rotate sp e g (T (turn g⁻¹ x)) := by
  rw [symmetrize,_root_.smul_apply,_root_.sum_apply]
  rfl

theorem symmetrize_turn (T : L →L[ℝ] κ → ℝ) (g : Group3) (x : L) :
    rotate sp e g (symmetrize sp e T x) = symmetrize sp e T (turn g x) := by
  rw [symmetrize_apply,symmetrize_apply,map_smul,map_sum]
  refine congrArg (_ • ·) (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_)
  change _ = rotate sp e (g*h) (T (turn (g*h)⁻¹ (turn g x)))
  rw [← bandTurn_mul,mul_inv_rev,inv_mul_cancel_right,rotate_mul]

theorem symmetrize_right {D : (κ → ℝ) →L[ℝ] L} (hD : Commutes sp e D)
    {T : L →L[ℝ] κ → ℝ} (hT : ∀ x, D (T x) = x) (x : L) :
    D (symmetrize sp e T x) = x := by
  rw [symmetrize_apply,map_smul,map_sum]
  have he (g : Group3) : D (rotate sp e g (T (turn g⁻¹ x))) = x := by
    rw [hD,hT,← bandTurn_mul,mul_inv_cancel]
    exact Subtype.ext (by rw [bandTurn_apply,map_one]; rfl)
  simp only [he,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (show (Fintype.card Group3:ℝ) ≠ 0 by positivity),one_smul]

def turnCost : ℝ :=
  ‖(Fintype.card Group3:ℝ)⁻¹‖ * ∑ g : Group3, ‖rotate sp e g‖

theorem symmetrize_norm (T : L →L[ℝ] κ → ℝ) :
    ‖symmetrize sp e T‖ ≤ turnCost sp e * ‖T‖ := by
  have h₀ : 0 ≤ turnCost sp e := mul_nonneg (norm_nonneg ((Fintype.card Group3:ℝ)⁻¹)) (sum_nonneg fun g _ => norm_nonneg (rotate sp e g))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h₀ (norm_nonneg T)) fun x => ?_
  rw [symmetrize_apply,norm_smul,turnCost,mul_assoc,mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ((Fintype.card Group3:ℝ)⁻¹))
  refine (norm_sum_le univ (fun g : Group3 => rotate sp e g (T (turn g⁻¹ x)))).trans ?_
  refine sum_le_sum fun g _ => ?_
  refine ((rotate sp e g).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (rotate sp e g)))
  exact (T.le_opNorm _).trans_eq (by rw [Eliminate.bandTurn_norm])

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
