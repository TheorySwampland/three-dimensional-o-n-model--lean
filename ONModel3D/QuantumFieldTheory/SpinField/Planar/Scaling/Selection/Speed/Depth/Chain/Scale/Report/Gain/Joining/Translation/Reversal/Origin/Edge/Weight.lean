module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Region
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The integrable sixth power majorant rescales exactly in dimension three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open MeasureTheory Filter
open Network.Volume (Space)
open scoped Classical Topology
namespace Far

variable {L K r : ℝ} {X : Finset Site} {n : ℕ} {z : Space}


def weight (z : Space) := ((1 + ‖z‖)⁻¹)^6

theorem weight_nonneg (z : Space) : 0 ≤ weight z := by
  unfold weight
  positivity

theorem weight_finite : Integrable weight volume := by
  have h := integrable_one_add_norm (μ := volume) (E := Space) (r := ((6:ℕ) : ℝ))
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine h.congr (Eventually.of_forall fun z => ?_)
  change (1 + ‖z‖) ^ (-((6:ℕ) : ℝ)) = weight z
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖z‖),Real.rpow_natCast,weight,inv_pow]

def mass : ℝ := 64 * ∫ z : Space, weight z

theorem mass_nonneg : 0 ≤ mass := by
  exact mul_nonneg (by norm_num) (integral_nonneg weight_nonneg)

theorem weight_scale (hL : 0 < L) (hz : L ≤ ‖z‖) :
    (‖z‖⁻¹)^6 ≤ (64 * (L⁻¹)^6) * weight (L⁻¹ • z) := by
  have hd : 0 < ‖z‖ := hL.trans_le hz
  have h : ‖z‖⁻¹ ≤ 2 * L⁻¹ * (1 + ‖L⁻¹ • z‖)⁻¹ := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hL.le)]
    field_simp
    linarith only [hz]
  refine (pow_le_pow_left₀ (by positivity) h 6).trans_eq ?_
  rw [mul_pow,mul_pow,weight]
  norm_num

theorem weight_integral (hL : 0 < L) (K : ℝ) :
    (∫ z : Space, (K * (64 * (L⁻¹)^6)) * weight (L⁻¹ • z)) =
      K * mass * (L⁻¹)^3 := by
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume weight hL.le,
    finrank_euclideanSpace_fin,smul_eq_mul,mass]
  field_simp

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
