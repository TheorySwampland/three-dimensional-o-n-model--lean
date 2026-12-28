module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Fiberwise
import Mathlib.Algebra.Order.Chebyshev

/-! Orthogonal cells conditional on the spins of a collar. The signed
compression and its positive correction are direct integrals over the
same measure. One family of tests controls both adjoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open FixedCenter.Large.Projection (lift)
open scoped InnerProductSpace

structure Collar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : Type*) where
  bin : Ω → Partition E J
  measurable : AEStronglyMeasurable (fun z => (bin z).cell) μ

namespace Collar

variable {Ω E J : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype J] {μ : Measure Ω} (c : Collar μ E J) (Y : Fiberwise μ E)

set_option maxHeartbeats 480000 in
private theorem combined (b : ℝ → ℝ) (hb : Continuous b) :
    AEStronglyMeasurable (fun z => (c.bin z).assemble fun i j =>
      b ((c.bin z).entry (Y.op z) i j)) μ := by
  have h : Continuous (fun t : (J → E) × (E →L[ℝ] E) =>
      ∑ i, ∑ j, b ⟪t.1 i,t.2 (t.1 j)⟫_ℝ • rankOne ℝ (t.1 i) (t.1 j)) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hv (k : J) : Continuous (fun t : (J → E) × (E →L[ℝ] E) => t.1 k) :=
      (continuous_apply k).comp continuous_fst
    refine (hb.comp ((hv i).inner (continuous_snd.clm_apply (hv j)))).smul ?_
    exact ((rankOne ℝ).continuous.comp (hv i)).clm_apply (hv j)
  have ht := h.comp_aestronglyMeasurable (c.measurable.prodMk Y.measurable)
  simpa only [Function.comp_apply,Partition.assemble,Partition.entry] using ht

def signed : Fiberwise μ E where
  op z := (c.bin z).middle (Y.op z)
  measurable := by
    simp_rw [Partition.middle_eq]
    exact c.combined Y id continuous_id
  bound z := (c.bin z).norm_middle (Y.bound z)

def corrected : Fiberwise μ E where
  op z := (c.bin z).corrected (Y.op z)
  measurable := by
    have hn : Continuous (fun T : E →L[ℝ] E => (max 1 ‖T‖)⁻¹ • T) :=
      ((continuous_const.max continuous_id.norm).inv₀
        fun _ => (lt_max_of_lt_left zero_lt_one).ne').smul continuous_id
    exact hn.comp_aestronglyMeasurable
      (c.combined Y (fun x => max x 0) (continuous_id.max continuous_const))
  bound z := (c.bin z).norm_corrected _

variable [CompleteSpace E]

theorem preserves {I : Type} [Fintype I] (U : Plane I →ₗᵢ[ℝ] Lp E 2 μ)
    (h : ∀ f : Test I, (∀ x, 0 ≤ f x) →
      ∀ᵐ z ∂μ, ∀ i, 0 ≤ ⟪U (lift f) z,(c.bin z).cell i⟫_ℝ) :
    Preserves ((c.corrected Y).pull U) := by
  refine (c.corrected Y).pull_positive U fun f g hf hg => ?_
  filter_upwards [h f hf,h g hg] with z hz hy
  exact (c.bin z).nonnegative (Y.op z) hz hy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]


def defect (a : J × J) (z : Ω) := max (-((c.bin z).entry (Y.op z) a.1 a.2)) 0

def cost (v : Lp E 2 μ) (z : Ω) : ℝ :=
  (4 * Fintype.card (J × J) : ℝ) * ∑ a, (c.defect Y a z)^2 * ‖v z‖^2

omit [CompleteSpace E] [Fintype J] in
theorem defect_le (a : J × J) (z : Ω) : c.defect Y a z ≤ 1 := by
  refine max_le ((neg_le_abs _).trans ((abs_real_inner_le_norm ..).trans ?_)) zero_le_one
  exact (mul_le_of_le_one_left (norm_nonneg _) ((c.bin z).bound _)).trans
    ((Y.short z _).trans ((c.bin z).bound _))

omit [CompleteSpace E] [Fintype J] in
theorem defect_integrable (v : Lp E 2 μ) (a : J × J) :
    Integrable (fun z => (c.defect Y a z)^2 * ‖v z‖^2) μ := by
  have h : Continuous (fun t : (J → E) × (E →L[ℝ] E) =>
      max (-⟪t.1 a.1,t.2 (t.1 a.2)⟫_ℝ) 0) := by fun_prop
  have hm : AEStronglyMeasurable (c.defect Y a) μ :=
    h.comp_aestronglyMeasurable (c.measurable.prodMk Y.measurable)
  refine (Lp.memLp v).norm.integrable_sq.mono ?_ ?_
  · exact (hm.pow 2).mul ((Lp.aestronglyMeasurable v).norm.pow 2)
  · refine .of_forall fun z => ?_
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (le_max_right ..) (c.defect_le Y a z))

omit [CompleteSpace E] in
theorem cost_integrable (v : Lp E 2 μ) : Integrable (c.cost Y v) μ :=
  (integrable_finsetSum Finset.univ (fun a _ => c.defect_integrable Y v a)).const_mul _

omit [CompleteSpace E] in
theorem cost_eq (v : Lp E 2 μ) :
    (∫ z, c.cost Y v z ∂μ) =
      (4 * Fintype.card (J × J) : ℝ) * ∑ a, ∫ z, (c.defect Y a z)^2 * ‖v z‖^2 ∂μ := by
  unfold cost
  rw [integral_const_mul,integral_finsetSum _ (fun a _ => c.defect_integrable Y v a)]

omit [CompleteSpace E] in
private theorem estimate (v : Lp E 2 μ) (z : Ω) {T : E →L[ℝ] E}
    (h : ‖T‖ ≤ 2 * (c.bin z).loss (Y.op z)) : ‖T (v z)‖^2 ≤ c.cost Y v z := by
  have he := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => c.defect Y a z)
  have hs : (∑ a, c.defect Y a z) = (c.bin z).loss (Y.op z) := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hs,Finset.card_univ] at he
  refine (pow_le_pow_left₀ (norm_nonneg _) (T.le_of_opNorm_le h _) 2).trans ?_
  rw [cost,mul_pow,mul_pow,← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2^2)).trans_eq (by ring))
    (sq_nonneg _)

theorem error (U : H →ₗᵢ[ℝ] Lp E 2 μ) (x : H) :
    ‖(c.corrected Y).pull U x - (c.signed Y).pull U x‖ ^ 2 ≤ ∫ z, c.cost Y (U x) z ∂μ := by
  refine ((c.corrected Y).pull_error (c.signed Y) U x).trans ?_
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (c.cost_integrable Y (U x)) (.of_forall fun z => ?_)
  exact c.estimate Y _ z ((c.bin z).correct_bound (Y.bound z))

theorem dual_error (U : H →ₗᵢ[ℝ] Lp E 2 μ) (x : H) :
    ‖adjoint ((c.corrected Y).pull U) x - adjoint ((c.signed Y).pull U) x‖ ^ 2 ≤
      ∫ z, c.cost Y (U x) z ∂μ := by
  rw [← Fiberwise.dual_pull,← Fiberwise.dual_pull]
  refine ((c.corrected Y).dual.pull_error (c.signed Y).dual U x).trans ?_
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (c.cost_integrable Y (U x)) (.of_forall fun z => ?_)
  refine c.estimate Y _ z ?_
  change ‖adjoint ((c.bin z).corrected (Y.op z)) -
    adjoint ((c.bin z).middle (Y.op z))‖ ≤ _
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact (c.bin z).correct_bound (Y.bound z)

end Collar
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
