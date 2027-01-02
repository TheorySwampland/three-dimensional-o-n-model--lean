module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Express the area estimate in the scale of the true exponent. The
same constant applies to every division and depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control


open Atlas (Cell)
open Network Network.Flow
open Letter.Period.Magnetic (N)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Real (exp)

variable {κ : Type} {F : Frame κ} (M : Model F) {δ ε : ℝ} {n : ℕ}
    {j : Cell n} {f : SpinTest 2}

def price := 2*unit_price M * factor M * areaCost * 4^3

theorem price_pos : 0 < price M := by
  have := unit_price_pos M
  have := factor_pos M
  have := areaCost_pos
  unfold price
  positivity

variable {M}
    (u : Disk (1/(n:ℝ)) j.center)
    (h : Admissible M (1/(n:ℝ)) δ)

theorem size (hε : 0 ≤ ε) (hf : Hard.Small ε f) :
    ‖u.packet h f‖ ≤ price M * ε * scale n δ := by
  refine (u.norm_packet h hε hf (Cell.center_norm _)).trans_eq ?_
  have hr := h.pos
  have he : scale n δ = (1/(n:ℝ))^3 * ((1/(n:ℝ))⁻¹)^δ := by
    rw [scale,Real.rpow_sub hr,Real.inv_rpow hr.le,div_eq_mul_inv]
    norm_num
  rw [he,price,legRate]
  ring

theorem paid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : N Graph →L[ℝ] E) {C D : ℝ} (hc : ‖P‖ ≤ C) (hd : C * price M ≤ D)
    (hε : 0 ≤ ε) (hf : Hard.Small ε f) :
    ‖P (u.packet h f)‖ ≤ D * ε * scale n δ := by
  refine (P.le_of_opNorm_le hc _).trans ((mul_le_mul_of_nonneg_left (size u h hε hf)
    ((norm_nonneg _).trans hc)).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hε)
    (Real.rpow_nonneg h.pos.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control
end
