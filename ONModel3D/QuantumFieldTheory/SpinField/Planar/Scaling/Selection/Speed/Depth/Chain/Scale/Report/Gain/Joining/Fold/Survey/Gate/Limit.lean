module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Inspection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! After the dilation is fixed, use as small a one-shell alarm probability as needed and raise the inspection width to attain it at every position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset Real Filter
open Joining.Projection (costAt)
open scoped Classical Topology

variable {d D θ t : ℝ}

theorem low_cost (hd : 0 < d) (hD : 0 < D) (hθ : 0 < θ) :
    ∃ H : ℝ, ∀ v : ℕ, H ≤ v → costAt d D v ≤ θ := by
  refine ⟨max 1 (192*D/(θ*d^4)),fun v hv => ?_⟩
  obtain ⟨hv,hw⟩ := max_le_iff.mp hv
  have he := pow_div_factorial_le_exp (d*(v:ℝ)) (by positivity) 4
  norm_num [Nat.factorial] at he
  have hk := (div_le_iff₀ (by positivity : 0 < θ*d^4)).mp hw
  have hg : (1+(v:ℝ))^3 ≤ (2*(v:ℝ))^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hv]) _
  rw [costAt,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hg hD.le).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left he hθ.le))
  linarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (v:ℝ)^3)]

theorem low_rate (ht : 100 ≤ t) :
    0 < (t^4)⁻¹ ∧ (t^4)⁻¹ ≤ 1 ∧
    3*t^(-(24:ℝ)) ≤ ((t^4)⁻¹)^4 ∧
    t^2*(t*(2*(t^4)⁻¹)) < 1 := by
  have h₀ : 1 ≤ t := by linarith only [ht]
  have h₁ := zero_lt_one.trans_le h₀
  refine ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ h₀),?_,?_⟩
  · rw [rpow_neg h₁.le,show (24:ℝ) = ((24:ℕ):ℝ) by norm_num,rpow_natCast,inv_pow,← pow_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity)]
    have hh : 3 ≤ t^8 := (show 3 ≤ t by linarith only [ht]).trans
      (le_self_pow₀ h₀ (by decide))
    change t^16*3 ≤ t^(16+8:ℕ)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  field_simp
  linarith only [ht]

theorem one_alarm (ht : 100 ≤ t) :
    ∃ θ > (0:ℝ), θ ≤ t^(-(24:ℝ)) ∧ 3*θ ≤ exp (-(t^(1:ℝ))) := by
  have hp : 0 < t := by linarith only [ht]
  refine ⟨min (t^(-(24:ℝ))) (exp (-(t^(1:ℝ)))/3),by positivity,min_le_left _ _,?_⟩
  exact (le_div_iff₀' (by norm_num : 0 < (3:ℝ))).mp (min_le_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
