module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Error
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Error


import Mathlib.Tactic.Positivity

/-! Express the square-integral bounds in the probability-row
metric used by the finite-to-infinite transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory
open Selection.Letter.Packet.Field.Plane.Vertex (ProbabilityRow rowDistance rowDistance_bound)
open scoped ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {A B : Ω → ι → ℝ}

private theorem rowDistance_nonneg (a b : ι → ℝ) : 0 ≤ rowDistance a b :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem rowDistance_lpNorm
    (hA : ∀ i, AEStronglyMeasurable (fun ω => A ω i) μ)
    (hB : ∀ i, AEStronglyMeasurable (fun ω => B ω i) μ) :
    lpNorm (fun ω => rowDistance (A ω) (B ω)) 2 μ =
      Real.sqrt (∫ ω, (rowDistance (A ω) (B ω))^2 ∂μ) := by
  have hM : AEStronglyMeasurable (fun ω => rowDistance (A ω) (B ω)) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((hA i).sub (hB i)).norm
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp) hM]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,invOf_eq_inv,one_div]
  simp only [Real.norm_of_nonneg (rowDistance_nonneg _ _),Real.sqrt_eq_rpow]

theorem rowDistance_lpNorm_of_square
    (hA : ∀ i, AEStronglyMeasurable (fun ω => A ω i) μ)
    (hB : ∀ i, AEStronglyMeasurable (fun ω => B ω i) μ)
    {C : ℝ} (hC : (∫ ω, (rowDistance (A ω) (B ω))^2 ∂μ) ≤ C) :
    lpNorm (fun ω => rowDistance (A ω) (B ω)) 2 μ ≤ Real.sqrt C := by
  rw [rowDistance_lpNorm hA hB]
  exact Real.sqrt_le_sqrt hC

theorem rowDistance_square_le_four [IsProbabilityMeasure μ]
    (hA : ∀ᵐ ω ∂μ, ProbabilityRow (A ω)) (hB : ∀ᵐ ω ∂μ, ProbabilityRow (B ω)) :
    (∫ ω, (rowDistance (A ω) (B ω))^2 ∂μ) ≤ 4 := by
  have hI : Integrable (fun _ : Ω => (4:ℝ)) μ := integrable_const _
  have hh : (∫ _ : Ω, (4:ℝ) ∂μ) = 4 := by simp
  rw [← hh]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hI ?_
  filter_upwards [hA,hB] with ω ha hb
  exact (pow_le_pow_left₀ (rowDistance_nonneg _ _) (rowDistance_bound ha hb) 2).trans_eq (by norm_num)

theorem rowDistance_lpNorm_le_two [IsProbabilityMeasure μ]
    (hA : ∀ i, AEStronglyMeasurable (fun ω => A ω i) μ)
    (hB : ∀ i, AEStronglyMeasurable (fun ω => B ω i) μ)
    (ha : ∀ᵐ ω ∂μ, ProbabilityRow (A ω)) (hb : ∀ᵐ ω ∂μ, ProbabilityRow (B ω)) :
    lpNorm (fun ω => rowDistance (A ω) (B ω)) 2 μ ≤ 2 := by
  exact (rowDistance_lpNorm_of_square hA hB (rowDistance_square_le_four ha hb)).trans_eq (by rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
