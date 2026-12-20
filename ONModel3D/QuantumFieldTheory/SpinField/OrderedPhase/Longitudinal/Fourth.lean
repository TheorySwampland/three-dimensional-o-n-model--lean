module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Block
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Gaussian
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.GreenScale
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Centering
import Mathlib.Data.Finsupp.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Fourth moment of the centered scalar box average. The source has
constant unit spin direction before normalization. Taking the side
length as the Green scale identifies the volume exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory QFTInfra.Foundation
open scoped InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Infrared

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_window_fourth_bound (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (e : Spin N) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 1 ≤ b →
      (∫ σ, ((((box b).card : ℝ)⁻¹ • windowSum b
        (fun τ : SpinConfiguration N => ⟪e.val,(τ 0).val⟫_ℝ)) σ -
        ⟪e.val,magnetization ν⟫_ℝ)^4 ∂ν.toMeasure) ≤ C / (b : ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := exists_greenForm_scale_bound
  refine ⟨((2*2).factorial : ℝ) * Real.exp (1/2) * (2*C / β)^2, by positivity, fun b hb => ?_⟩
  let R := 2 * (b : ℝ) + 1
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hR : 1 ≤ R := by unfold R; linarith
  have hR' := zero_lt_one.trans_le hR
  have hcard : ((box b).card : ℝ) = R^3 := by
    rw [Pressure.box_card]
    push_cast
    rfl
  have hn : ((box b).card : ℝ) ≠ 0 := by rw [hcard]; positivity
  let f : Source N := Finsupp.indicator (box b) fun _ _ => e.val
  let F : Source N := ((box b).card : ℝ)⁻¹ • f
  have hs : f.support ⊆ box b := Finsupp.support_indicator_subset _ _
  have hf (x : Site) (hx : x ∈ box b) : f x = e.val := Finsupp.indicator_of_mem hx _
  have hsum (n : ℕ) : (∑ x ∈ f.support, ‖f x‖^n) ≤ R^3 := by
    refine (Finset.sum_le_sum (s := f.support) (g := fun _ => (1 : ℝ))
      (fun x hx => by simp [hf x (hs hx)])).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← hcard]
    exact_mod_cast Finset.card_le_card hs
  have hg : greenForm f ≤ C * (1^2 + 1) * R^5 * 1^2 :=
    H R 1 1 hR zero_le_one zero_le_one N f
      (by simpa only [pow_one, one_mul, mul_one] using hsum 1)
      (by simpa only [one_pow, one_mul, mul_one] using hsum 2)
  have hG : greenForm F ≤ 2*C / (b : ℝ) := by
    rw [show F = ((box b).card : ℝ)⁻¹ • f from rfl, greenForm_smul, hcard]
    refine (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans ?_
    calc
      _ = 2*C / R := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hb' (by unfold R; linarith)
  have hc (σ : SpinConfiguration N) : couple f σ = ∑ x ∈ box b, ⟪e.val,(σ x).val⟫_ℝ := by
    rw [couple, pair_eq_sum _ _ hs]
    exact Finset.sum_congr rfl fun x hx => by rw [hf x hx]
  have hi (x : Site) : Integrable (fun τ : SpinConfiguration N => ⟪e.val,(τ x).val⟫_ℝ)
      ν.toMeasure := (continuous_const.inner (𝕜 := ℝ) (continuous_spin N x)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hm (x : Site) : (∫ τ, ⟪e.val,(τ x).val⟫_ℝ ∂ν.toMeasure) = ⟪e.val,magnetization ν⟫_ℝ := by
    rw [integral_inner (integrable_spin ν x), mean_spin_eq he.2.1]
  have heq (σ : SpinConfiguration N) :
      (((box b).card : ℝ)⁻¹ • windowSum b (fun τ : SpinConfiguration N => ⟪e.val,(τ 0).val⟫_ℝ)) σ -
      ⟪e.val,magnetization ν⟫_ℝ = centered ν F σ := by
    simp only [Pi.smul_apply, smul_eq_mul, windowSum_apply, shift, add_zero,
      centered, F, couple_smul, hc]
    rw [integral_const_mul, integral_finsetSum _ (fun x _ => hi x)]
    simp only [hm, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn]
  simp only [heq]
  refine (centered_even_moment he hβ F 2).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (greenForm_nonneg F) hβ.le)
    (div_le_div_of_nonneg_right hG hβ.le) 2) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
