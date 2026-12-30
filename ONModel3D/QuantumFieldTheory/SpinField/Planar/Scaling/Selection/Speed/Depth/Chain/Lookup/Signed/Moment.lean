module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Primary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A scale in a bounded interval transfers a fourth moment bound on
a target to a second moment bound for an approximate mean. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b H V : ℝ}

theorem scale_square (hb : 0 < b) (hh : b ≤ H) (x y : E) :
    ‖x‖^2 ≤ 2 * H^2 * (‖b⁻¹ • x - y‖^2 + (1 + ‖y‖^4)) := by
  have hn : ‖x‖ ≤ H * (‖b⁻¹ • x - y‖ + ‖y‖) := by
    calc
      _ = b * ‖b⁻¹ • x‖ := by
        rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hb).le,mul_inv_cancel_left₀ hb.ne']
      _ ≤ _ := mul_le_mul hh (norm_le_norm_sub_add _ _) (norm_nonneg _) (hb.le.trans hh)
  refine (pow_le_pow_left₀ (norm_nonneg x) hn 2).trans ?_
  rw [mul_pow,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith only [sq_nonneg (‖b⁻¹ • x - y‖ - ‖y‖),sq_nonneg (‖y‖^2 - 1)]) (sq_nonneg H)

theorem mean_square {π : State} {X Y : Ω → E} (hb : 0 < b) (hh : b ≤ H)
    (hx : Continuous X) (hy : Continuous Y)
    (h₁ : (∫ σ, ‖b⁻¹ • X σ - Y σ‖^2 ∂π.toMeasure) ≤ 1)
    (h₂ : (∫ σ, ‖Y σ‖^4 ∂π.toMeasure) ≤ V) :
    (∫ σ, ‖X σ‖^2 ∂π.toMeasure) ≤ 2 * H^2 * (1 + (1 + V)) := by
  have hi : Integrable (fun σ => ‖b⁻¹ • X σ - Y σ‖^2) π.toMeasure :=
    (((hx.const_smul b⁻¹).sub hy).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => ‖Y σ‖^4) π.toMeasure :=
    (hy.norm.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (fun σ => 1 + ‖Y σ‖^4) π.toMeasure := (integrable_const _).add hj
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hi.add hk).const_mul (2*H^2)) (.of_forall fun σ => scale_square hb hh (X σ) (Y σ))).trans ?_
  rw [integral_const_mul,integral_add' hi hk,integral_add (integrable_const _) hj]
  simp only [integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ (add_le_add le_rfl h₂)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed
end
