module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The available radii grow exponentially with the stencil level. Their
reciprocal powers and all calibration losses share one rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Filter Reference
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul)
open QFTInfra.Foundation (Point radius Config)
open Network.Diagram (radius_triangle radius_distance_comm)
open Seed (Stencil)
open Letter.Period.Magnetic.Short (snap)
open Selection.Return.Local.Smooth (sites)
open Survey (Index)
open scoped Classical Topology

variable {m j n g : ℕ} {x y : Point 2} {D R C ε : ℝ}

open Real
variable {β σ : ℝ}

theorem interval (hβ : 1 < β) {d : ℝ} (hl : β^(-(j:ℝ)/3) ≤ d) (hu : d ≤ β) :
    exp (log β/3 * j)^2 ≤ β^j * d ∧ β^j * d ≤ β*exp (log β*j) := by
  have hp := zero_lt_one.trans hβ
  have h : β^j = exp (log β*j) := by rw [← rpow_natCast,rpow_def_of_pos hp]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (pow_nonneg hp.le _))
    rw [h,sq,← exp_add,rpow_def_of_pos hp,← exp_add]
    exact (congrArg exp (by ring)).le
  rw [← h,mul_comm β (β^j)]
  exact mul_le_mul_of_nonneg_left hu (pow_nonneg hp.le _)

theorem radius_lower (hR : 0 < R) {T : ℝ} (ht : 0 < T)
    (hD : T^2 ≤ D) (hw : D ≤ C * R) (hc : 2*C ≤ T) : 2*T ≤ R := by
  apply le_of_mul_le_mul_left _ ht
  have he := mul_le_mul_of_nonneg_right hc hR.le
  linarith only [he,hw,hD]

theorem gain (hσ : 0 < σ) {a : ℝ}
    (hR : 2*exp (a*j) ≤ R) : (2/R)^σ ≤ exp (-(a*σ)*j) := by
  have hr := (mul_pos (by norm_num : (0:ℝ) < 2) (exp_pos _)).trans_le hR
  have ht : 2/R ≤ exp (-(a*(j:ℝ))) := by
    rw [exp_neg,← one_div,div_le_div_iff₀ hr (exp_pos _),one_mul]
    exact hR
  refine (rpow_le_rpow (by positivity) ht hσ.le).trans_eq ?_
  rw [rpow_def_of_pos (exp_pos _),log_exp]
  congr 1
  ring

theorem envelope {δ : ℝ} (hD : 1 ≤ D) (hd : D ≤ β*exp (log β*j))
    (hc : 0 ≤ C) (hh : C*β ≤ exp j) (hδ : δ ≤ 1) :
    C*D^δ ≤ exp ((1 + log β)*j) := by
  have h : D^δ ≤ D := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hD hδ
  rw [add_mul,one_mul,exp_add]
  refine (mul_le_mul_of_nonneg_left (h.trans hd) hc).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
