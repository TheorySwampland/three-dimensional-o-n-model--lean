module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Tangent
public import UniqueCFT.Conformal.Kelvin.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! In a centered chart the Householder change to the reference
chart is one shifted inversion, except for the reference chart itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


open UniqueCFT.Kelvin (inv)
variable {z : Space} {x : Point 2}

def pole (z : Space) := coord north (-z)

def modulus (z : Space) := 4 / unit (pole z)

theorem modulus_pos (z : Space) : 0 < modulus z := div_pos (by norm_num) (unit_pos _)

theorem pole_image (hz : ‖z‖ = 1) (hn : z ≠ north) :
    stereo (pole z) = -z := by
  have hh := chart_coord north_norm ((norm_neg z).trans hz) (fun h => hn (neg_injective h))
  rw [chart,swing_self] at hh
  exact hh

theorem pole_chart (hz : ‖z‖ = 1) (hn : z ≠ north) :
    chart z (pole z) = -north := by
  rw [chart,pole_image hz hn,map_neg]
  exact congrArg Neg.neg ((congrArg (swing z) (swing_north hz).symm).trans (swing_involutive z north))

theorem pole_avoid (hz : ‖z‖ = 1) (hn : z ≠ north) (hx : x ∈ openDomain z north) :
    x ≠ pole z := by
  rintro rfl
  exact hx (pole_chart hz hn)

theorem pole_factor (hz : ‖z‖ = 1) (hn : z ≠ north) (hx : x ∈ openDomain z north) :
    4 * unit (change z north x) = (unit x * unit (pole z)) *
      QFTInfra.Foundation.radius (x - pole z)^2 := by
  have h := pole_dist (change z north x)
  rw [chart_change hz north_norm hx,← pole_chart hz hn,chart_dist] at h
  have h₂ := congrArg (fun t : ℝ => t^2) h.symm
  simpa only [mul_pow,Real.sq_sqrt (unit_pos _).le,
    Real.sq_sqrt (mul_pos (unit_pos _) (unit_pos _)).le,show (2:ℝ)^2 = 4 by norm_num] using h₂

theorem pole_axis (hz : ‖z‖ = 1) (hn : z ≠ north) (i : Fin 3) :
    2 * (north-z) i.castSucc = (north-z) 3 * pole z i := by
  have h : north - z = north + stereo (pole z) := by rw [pole_image hz hn,sub_eq_add_neg]
  rw [h,PiLp.add_apply,PiLp.add_apply,stereo_apply,stereo_last]
  have he : north i.castSucc = 0 := by fin_cases i <;> rfl
  rw [he,show north 3 = 1 by rfl]
  ring

theorem pole_line (hz : ‖z‖ = 1) (hn : z ≠ north) (hx : x ∈ openDomain z north) (i : Fin 3) :
    unit (change z north x) * (change z north x i - pole z i) =
      unit x * (x i - pole z i) := by
  let y := change z north x
  let c := 2 • (⟪north-z,stereo x⟫ / ‖north-z‖^2)
  have h : stereo y = -(c • (north-z) - stereo x) := by
    have he := chart_change hz north_norm hx
    rw [chart,swing_self,chart,swing_formula] at he
    rw [← smul_assoc] at he
    exact he
  have he (k : Fin 4) : stereo y k = -(c * (north-z) k - stereo x k) := by rw [h]; rfl
  have h₁ := he i.castSucc
  have h₂ := he 3
  rw [stereo_apply,stereo_apply] at h₁
  rw [stereo_last,stereo_last] at h₂
  change unit y * (y i - _) = _
  linear_combination h₁ - pole z i / 2 * h₂ - c / 2 * pole_axis hz hn i

theorem pole_change (hz : ‖z‖ = 1) (hn : z ≠ north) (hx : x ∈ openDomain z north) :
    change z north x = modulus z • inv (x - pole z) + pole z := by
  apply sub_eq_iff_eq_add.mp
  funext i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,UniqueCFT.Kelvin.inv,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,modulus]
  change change z north x i - pole z i = 4 / unit (pole z) *
    ((QFTInfra.Foundation.radius (x - pole z)^2)⁻¹ * (x i - pole z i))
  have hu := unit_pos x
  have hv := unit_pos (change z north x)
  have hw := unit_pos (pole z)
  have hr : 0 < QFTInfra.Foundation.radius (x - pole z) :=
    UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr (pole_avoid hz hn hx))
  apply mul_left_cancel₀ hv.ne'
  rw [pole_line hz hn hx i]
  have hf := pole_factor hz hn hx
  field_simp
  nlinarith only [congrArg (fun t : ℝ => t * (x i - pole z i)) hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
