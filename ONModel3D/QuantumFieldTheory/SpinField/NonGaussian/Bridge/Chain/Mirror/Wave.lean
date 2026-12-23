module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Domination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Two centred double windows against the hyperbolic cosine of a magnetic window. The expectation is an exponential series of the mixed readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Occupation
open StatisticalMechanics.LeeYang (mean prior partition)
open StatisticalMechanics.LayerBridge.Capacity (mean_add mean_const_mul)
open StatisticalMechanics.PhaseDiagram
open Prediction hiding unit mean
open Projection
open Probe (field field_continuous pairing)
variable {I E J : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype J] [DecidableEq J]
  {g : Graph I E} {v : I → ℝ} {W : J → I → ℝ} {a b : J} {τ c : ℝ}

omit [DecidableEq I] in
theorem mean_hasSum {H G : (I → Spin 2) → ℝ} (hH : Continuous H)
    {F : ℕ → (I → Spin 2) → ℝ} (hF : ∀ k, Continuous (F k)) {B : ℕ → ℝ} (hB : Summable B)
    (hb : ∀ k σ, |F k σ| ≤ B k) (h : ∀ σ, HasSum (fun k => F k σ) (G σ)) :
    HasSum (fun k => mean H (F k)) (mean H G) := by
  obtain ⟨D,hD⟩ := (isCompact_univ (X := I → Spin 2)).exists_bound_of_continuousOn
    (Real.continuous_exp.comp hH).continuousOn
  have hm (k : ℕ) : AEStronglyMeasurable (fun σ => F k σ * Real.exp (H σ)) (prior I 2) :=
    ((hF k).mul (Real.continuous_exp.comp hH)).aestronglyMeasurable
  have ht (k : ℕ) : ∀ᵐ σ ∂prior I 2, ‖F k σ * Real.exp (H σ)‖ ≤ B k * D :=
    .of_forall fun σ => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hb k σ) (hD σ (Set.mem_univ σ)) (abs_nonneg _)
        ((abs_nonneg _).trans (hb k σ))
  have hs : HasSum (fun k => ∫ σ, F k σ * Real.exp (H σ) ∂prior I 2)
      (∫ σ, G σ * Real.exp (H σ) ∂prior I 2) :=
    hasSum_integral_of_dominated_convergence (fun k _ => B k * D) hm ht
      (.of_forall fun _ => hB.mul_right D) (integrable_const _)
      (.of_forall fun σ => (h σ).mul_right _)
  exact hs.div_const (partition H)

def centre (W : J → I → ℝ) (a b : J) (c : ℝ) (σ : I → Spin 2) :=
  (dial (W a) 1 σ - c) * (dial (W b) 1 σ - c)

def wave (g : Graph I E) (W : J → I → ℝ) (a b : J) (v : I → ℝ) (τ c : ℝ) :=
  mean (LY.energy g 1) (fun σ => centre W a b c σ * Real.cosh (τ * field v 1 σ))

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem wave_exp (g : Graph I E) (W : J → I → ℝ) (a b : J) (v : I → ℝ) (τ c : ℝ) :
    wave g W a b v τ c = 1/2 * (mean (LY.energy g 1)
      (fun σ => centre W a b c σ * Real.exp (τ * field v 1 σ)) +
        mean (LY.energy g 1) (fun σ => centre W a b c σ * Real.exp (-τ * field v 1 σ))) := by
  have hG (r : ℝ) : Continuous (fun σ => centre W a b c σ * Real.exp (r * field v 1 σ)) :=
    (((continuous_dial _ _).sub continuous_const).mul
      ((continuous_dial _ _).sub continuous_const)).mul
        (Real.continuous_exp.comp (continuous_const.mul (field_continuous _ _)))
  rw [← mean_add _ (hG τ) (hG (-τ)) (LY.admits g 1).1,← mean_const_mul,wave]
  congr 1
  funext σ
  rw [Real.cosh_eq,neg_mul]
  ring

def combined (g : Graph I E) (W : J → I → ℝ) (a b : J) (v : I → ℝ) (c : ℝ) (k : ℕ) :=
  Panel.mixed g v k W {a,b} 1 - c * (Panel.mixed g v k W {a} 1 + Panel.mixed g v k W {b} 1) +
    c^2 * Panel.mixed g v k W ∅ 1

theorem combined_mean [Nonempty I] (g : Graph I E) (hab : a ≠ b) (v : I → ℝ) (c : ℝ) (k : ℕ) :
    mean (LY.energy g 1) (fun σ => field v 1 σ^(2*k) * centre W a b c σ) =
      pairing k * combined g W a b v c k := by
  have h := (LY.admits g 1).1
  have hp := (Probe.pairing_pos k).ne'
  have hX := (field_continuous v (1 : I → ℝ)).pow (2*k)
  let F : Fin 4 → (I → Spin 2) → ℝ := ![fun σ => field v 1 σ^(2*k) * ∏ j ∈ {a,b}, dial (W j) 1 σ,
    fun σ => field v 1 σ^(2*k) * ∏ j ∈ {a}, dial (W j) 1 σ,
    fun σ => field v 1 σ^(2*k) * ∏ j ∈ {b}, dial (W j) 1 σ,
    fun σ => field v 1 σ^(2*k) * ∏ j ∈ (∅ : Finset J), dial (W j) 1 σ]
  have hF (i) : Continuous (F i) := by
    fin_cases i <;> exact hX.mul (continuous_finsetProd _ fun j _ => continuous_dial ..)
  have hl := linear_sum _ h Finset.univ ![1,-c,-c,c^2] hF
  have he : (fun σ => field v 1 σ^(2*k) * centre W a b c σ) =
      fun σ => ∑ i, (![1,-c,-c,c^2] : Fin 4 → ℝ) i * F i σ := by
    funext σ
    simp [F,Fin.sum_univ_four,centre,Finset.prod_pair hab]
    ring
  rw [he,hl,combined,mixed_mean,mixed_mean,mixed_mean,mixed_mean]
  simp only [Fin.sum_univ_four,F,Matrix.cons_val]
  field_simp
  ring

theorem wave_sum [Nonempty I] (g : Graph I E) (hab : a ≠ b) (v : I → ℝ) (τ c : ℝ) :
    HasSum (fun k => τ^(2*k) / k.factorial * combined g W a b v c k) (wave g W a b v τ c) := by
  have h := (LY.admits g 1).1
  have hc : Continuous (centre W a b c) :=
    ((continuous_dial _ _).sub continuous_const).mul ((continuous_dial _ _).sub continuous_const)
  have hX := field_continuous v (1 : I → ℝ)
  obtain ⟨M,hM⟩ := (isCompact_univ (X := I → Spin 2)).exists_bound_of_continuousOn
    (continuous_const.mul hX : Continuous fun σ => τ * field v 1 σ).continuousOn
  obtain ⟨D,hD⟩ := (isCompact_univ (X := I → Spin 2)).exists_bound_of_continuousOn hc.continuousOn
  have hs := mean_hasSum h
    (F := fun k σ => centre W a b c σ * ((τ * field v 1 σ)^(2*k) / (2*k).factorial))
    (fun k => hc.mul (((continuous_const.mul hX).pow _).div_const _))
    (B := fun k => D * (M^(2*k) / (2*k).factorial))
    ((Real.hasSum_cosh M).summable.mul_left D) (fun k σ => ?_)
    (fun σ => (Real.hasSum_cosh (τ * field v 1 σ)).mul_left _)
  · refine hs.congr_fun fun k => ?_
    have hp := (Probe.pairing_pos k).ne'
    have he : (fun σ => centre W a b c σ * ((τ * field v 1 σ)^(2*k) / (2*k).factorial)) =
        fun σ => τ^(2*k) / (2*k).factorial * (field v 1 σ^(2*k) * centre W a b c σ) := by
      funext σ; rw [mul_pow]; ring
    rw [he,mean_const_mul,combined_mean g hab,Probe.pairing]
    field_simp
  have hu := Set.mem_univ σ
  rw [abs_mul,abs_div,abs_pow,abs_of_pos (show (0:ℝ) < (2*k).factorial by positivity)]
  exact mul_le_mul (hD σ hu) (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hM σ hu) _) (by positivity)) (by positivity)
    ((norm_nonneg _).trans (hD σ hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
