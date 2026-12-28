module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Point
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single spin against its true neighbours. The conditional
log density is Lipschitz in the spin with a uniform coefficient, even
at a critical inverse temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Channel

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian PhaseDiagram
open LayerBridge.Exterior (read continuous_read)
open scoped InnerProductSpace

abbrev Field := SpinConfiguration 2
abbrev State := ProbabilityMeasure Field

variable {ν : State}

def localLog (i : Site) (σ τ : Field) : ℝ :=
  Real.log (conditionalDensity betaChi {i} σ (read {i} τ))

def marginalLog (ν : State) (i : Site) (τ : Field) : ℝ :=
  Real.log (windowDensity 2 {i} (betaChi, ν) (read {i} τ))

/-- Conditional density of the neighbour vector relative to its
marginal, in logarithmic units. Only the spin at i is taken from τ. -/
def logRatio (ν : State) (i : Site) (σ τ : Field) : ℝ :=
  localLog i σ τ - marginalLog ν i τ

theorem continuous_localLog (i : Site) :
    Continuous fun x : Field × Field => localLog i x.1 x.2 :=
  ((continuous_conditionalDensity 2 {i}).comp
    ((continuous_const.prodMk continuous_fst).prodMk
      ((continuous_read {i}).comp continuous_snd))).log fun _ =>
        (conditionalDensity_pos _ _ _ _).ne'

theorem continuous_marginalLog (ν : State) (i : Site) :
    Continuous (marginalLog ν i) :=
  ((windowDensity 2 {i} _).continuous.comp (continuous_read {i})).log fun _ =>
    (windowDensity_pos _ _ _).ne'

theorem continuous_logRatio (ν : State) (i : Site) :
    Continuous fun x : Field × Field => logRatio ν i x.1 x.2 :=
  (continuous_localLog i).sub ((continuous_marginalLog ν i).comp continuous_snd)

private theorem change_spin (i : Site) (σ τ : Field) (x : Site) :
    ‖(fillRegion {i} σ (read {i} σ) x).val - (fillRegion {i} σ (read {i} τ) x).val‖ ≤
      ‖(σ i).val - (τ i).val‖ := by
  by_cases hx : x = i
  · simp [fillRegion, LayerBridge.Exterior.read, hx]
  · simp [fillRegion, hx]

private theorem change_bond (i : Site) (σ τ : Field) (x y : Site) :
    let u := fillRegion {i} σ (read {i} σ)
    let v := fillRegion {i} σ (read {i} τ)
    ‖⟪(u x).val, (u y).val⟫_ℝ - ⟪(v x).val, (v y).val⟫_ℝ‖ ≤
      2 * ‖(σ i).val - (τ i).val‖ := by
  intro u v
  have h₁ := norm_inner_le_norm (𝕜 := ℝ) ((u x).val - (v x).val) (u y).val
  have h₂ := norm_inner_le_norm (𝕜 := ℝ) (v x).val ((u y).val - (v y).val)
  rw [inner_sub_left, norm_eq_of_mem_sphere, mul_one] at h₁
  rw [inner_sub_right, norm_eq_of_mem_sphere, one_mul] at h₂
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ ⟪(v x).val, (u y).val⟫_ℝ _).trans
    (add_le_add (h₁.trans (change_spin i σ τ x)) (h₂.trans (change_spin i σ τ y)))

theorem local_bound (i : Site) (σ τ : Field) :
    localLog i σ σ - localLog i σ τ ≤ 12 * |betaChi| * ‖(σ i).val - (τ i).val‖ := by
  have hw (η : Pattern 2 {i}) : weight betaChi {i} (fun x => (σ x).val) η ≠ 0 :=
    Real.exp_ne_zero _
  have hz := (partition_pos betaChi {i} (fun x => (σ x).val)).ne'
  unfold localLog conditionalDensity
  rw [Real.log_div (hw _) hz, Real.log_div (hw _) hz, sub_sub_sub_cancel_right,
    weight_fill, weight_fill, Real.log_exp, Real.log_exp, ← mul_sub, ← sum_sub_distrib]
  apply (le_abs_self _).trans
  rw [abs_mul, ← Real.norm_eq_abs (∑ _ ∈ _, _)]
  have hn : ((incidentBonds {i}).card : ℝ) ≤ 6 := by exact_mod_cast incident_singleton_card i
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ (fun e _ =>
      change_bond i σ τ e.1 (e.1 + Pi.single e.2 1)))) (abs_nonneg betaChi)).trans
  rw [nsmul_eq_mul]
  calc
    _ ≤ |betaChi| * (6 * (2 * ‖(σ i).val - (τ i).val‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity)) (abs_nonneg _)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Channel
end
