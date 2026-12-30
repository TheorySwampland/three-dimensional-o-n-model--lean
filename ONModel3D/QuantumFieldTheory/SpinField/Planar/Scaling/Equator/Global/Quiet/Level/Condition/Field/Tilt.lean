module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Field.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Field.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Turn
import ONModel3D.StatisticalMechanics.LeeYang.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The likelihood of adding axial bonds to the common spin. The
information cost and every positive moment of the likelihood depend on
the zero-field quadratic form of the added bonds only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Tilt

open MeasureTheory StatisticalMechanics
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge.Prediction (density)
open NonGaussian.Bridge (vacuum)
open LayerBridge.Exterior (read continuous_read)
open Equator.Prior.Volume (Config)
open Current.Twist (action continuous_action)
open LeeYang (projection continuous_projection mean partition partition_pos)
open Sphere.Probe.Box (axial pair)
open scoped ENNReal

variable {Λ : Finset Site} {o : ↥Λ} {a b : ↥Λ → ℝ}

def value (o : ↥Λ) (a b : ↥Λ → ℝ) (σ : Config) : ℝ :=
  projection b 0 (relativeSpin o (read Λ σ)) - rise a b

theorem continuous_value (o : ↥Λ) (a b : ↥Λ → ℝ) : Continuous (value o a b) :=
  ((continuous_projection b 0).comp ((continuous_relativeSpin o).comp
    (continuous_read Λ))).sub continuous_const

private theorem combine (ho : Isolated o a) (hz : b o = 0) : Isolated o (a+b) :=
  ⟨by rw [Pi.add_apply,ho.zero,hz,zero_add],ho.left,ho.right⟩

private theorem ratio (ho : Isolated o a) (hz : b o = 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (σ : Config) :
    (profile (ghost betaChi_pos.le o ha)).f σ * Real.exp (value o a b σ) =
      (profile (ghost betaChi_pos.le o (add_nonneg ha hb))).f σ := by
  have h₁ := partition_pos (continuous_action a)
  have h₂ := partition_pos (continuous_action (a+b))
  simp only [profile,ghost_action ho ha,ghost_action (combine ho hz) (add_nonneg ha hb),
    ghost_vacuum ho ha,ghost_vacuum (combine ho hz) (add_nonneg ha hb),value,rise,Real.exp_sub,
    Real.exp_log h₁,Real.exp_log h₂,added,Real.exp_add]
  field_simp

theorem change (ho : Isolated o a) (hz : b o = 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (σ : Config) :
    (graphLaw (ghost betaChi_pos.le o (add_nonneg ha hb)) σ).toMeasure =
      (graphLaw (ghost betaChi_pos.le o ha) σ).toMeasure.withDensity
        (fun τ => ENNReal.ofReal (Real.exp (value o a b τ))) :=
  graph_change _ _ σ (continuous_value o a b) (ratio ho hz ha hb)

theorem mean_graph (ho : Isolated o a) (ha : 0 ≤ a) (σ : Config)
    {F : Pattern 2 Λ → ℝ} (hf : Continuous F) :
    (∫ τ, F (relativeSpin o (read Λ τ))
      ∂(graphLaw (ghost betaChi_pos.le o ha) σ).toMeasure) = mean (action Λ a) F := by
  have hp := graph_pattern (ghost betaChi_pos.le o ha) σ
  rw [← ghost_mean ho ha,← hp.map_eq]
  exact (integral_map hp.aemeasurable
    (hf.comp (continuous_relativeSpin o)).aestronglyMeasurable).symm

theorem charge (ho : Isolated o a) (hz : b o = 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (σ : Config) :
    (∫ τ, value o a b τ ∂(graphLaw (ghost betaChi_pos.le o (add_nonneg ha hb)) σ).toMeasure)
      ≤ pair 0 b b := by
  have hc : Continuous fun τ : Config => projection b 0 (relativeSpin o (read Λ τ)) :=
    (continuous_projection b 0).comp ((continuous_relativeSpin o).comp (continuous_read Λ))
  unfold value
  rw [integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
    mean_graph (combine ho hz) (add_nonneg ha hb) σ (continuous_projection b 0),
    integral_const,probReal_univ,one_smul]
  exact entropy ha hb

theorem moment (ho : Isolated o a) (ha : 0 ≤ a) (hb : 0 ≤ b) (σ : Config) {p : ℝ} (hp : 0 ≤ p) :
    (∫ τ, Real.exp (p * value o a b τ) ∂(graphLaw (ghost betaChi_pos.le o ha) σ).toMeasure)
      ≤ Real.exp (p^2 * pair 0 b b) := by
  have hc : Continuous fun η : Pattern 2 Λ => Real.exp (p * (projection b 0 η - rise a b)) :=
    (continuous_const.mul ((continuous_projection b 0).sub continuous_const)).rexp
  exact (mean_graph ho ha σ hc).trans_le
    ((exponential a b p).trans_le (Real.exp_le_exp.mpr (high ha hb hp)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Tilt
end
