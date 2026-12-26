module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Definition
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-! A fourth-moment norm and its averaging rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}

theorem fourth (μ : Measure Ω) (hf : Continuous f) :
    lpNorm f 4 μ ^ 4 = ∫ σ, f σ ^ 4 ∂μ := by
  have ht : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  have hs (x : ℝ) : ‖x‖ ^ ((4 : ℕ) : ℝ) = x ^ 4 := by
    rw [Real.rpow_natCast, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.measurable.aestronglyMeasurable, ht]
  simp only [hs]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) (by decide)

theorem fourth_le (hf : Continuous f) {b : ℝ} (hb : 0 ≤ b)
    (h : (∫ σ, f σ ^ 4 ∂μ) ≤ b ^ 4) : lpNorm f 4 μ ≤ b := by
  rw [← pow_le_pow_iff_left₀ lpNorm_nonneg hb (by decide : (4:ℕ) ≠ 0), fourth μ hf]
  exact h

variable [CompactSpace Ω]

theorem fourth_add (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Continuous f) (g : Ω → ℝ) :
    lpNorm (fun σ => f σ + g σ) 4 μ ≤ lpNorm f 4 μ + lpNorm g 4 μ :=
  lpNorm_add_le (hf.memLp_of_hasCompactSupport (.of_compactSpace _)) (by norm_num)

theorem fourth_distance (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Continuous f) (hg : Continuous g)
    (h : Ω → ℝ) :
    lpNorm (fun σ => f σ - h σ) 4 μ ≤
      lpNorm (fun σ => f σ - g σ) 4 μ + lpNorm (fun σ => g σ - h σ) 4 μ :=
  lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub
    (hf.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hg.memLp_of_hasCompactSupport (.of_compactSpace _)) (by norm_num)

theorem fourth_sum {I : Type} (μ : Measure Ω) [IsFiniteMeasure μ] {S : Finset I}
    (F : I → Ω → ℝ) (hF : ∀ i ∈ S, Continuous (F i)) :
    lpNorm (fun σ => ∑ i ∈ S, F i σ) 4 μ ≤ ∑ i ∈ S, lpNorm (F i) 4 μ := by
  rw [show (fun σ => ∑ i ∈ S, F i σ) = ∑ i ∈ S, F i by
    funext σ; rw [Finset.sum_apply]]
  exact lpNorm_sum_le (p := 4) (μ := μ) (fun i hi =>
    (hF i hi).memLp_of_hasCompactSupport (.of_compactSpace _)) (by norm_num)

variable [IsFiniteMeasure μ]

theorem fourth_average {I : Type} {S : Finset I} (hS : S.Nonempty) (F : I → Ω → ℝ)
    (hF : ∀ i ∈ S, Continuous (F i)) {b : ℝ}
    (hb : ∀ i ∈ S, lpNorm (F i) 4 μ ≤ b) :
    lpNorm (fun σ => (∑ i ∈ S, F i σ) / S.card) 4 μ ≤ b := by
  have hn := card_pos.mpr hS
  rw [lpNorm_fun_div_natCast hn.ne', div_le_iff₀ (by positivity)]
  exact (fourth_sum μ F hF).trans ((sum_le_sum hb).trans_eq (by
    rw [sum_const, nsmul_eq_mul, mul_comm]))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
