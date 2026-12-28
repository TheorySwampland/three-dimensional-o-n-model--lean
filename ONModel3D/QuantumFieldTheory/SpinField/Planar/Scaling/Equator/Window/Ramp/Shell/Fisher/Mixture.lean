module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Square
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Information variation across a refinement of the hidden law. Both
posterior means are computed on the same sample of the refined law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Filter Finset
open Stress.Fixed.Construction.Posterior.Precision
open scoped Topology


open ProbabilityTheory
open scoped ENNReal

variable {Ω K E : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [OpensMeasurableSpace Ω] [Fintype K] [MeasurableSpace E]
    {X : K → Ω → ℝ} {u v : K → ℝ}

def extra (μ : ProbabilityMeasure Ω) (π : ProbabilityMeasure E)
    (P : E → ProbabilityMeasure Ω) (X : K → Ω → ℝ)
    (u v : K → ℝ) (t : ℝ) (i : K) :=
  ∫ e, gain μ (P e) (curve X u v t) (X i) ∂π.toMeasure

def increment (μ : ProbabilityMeasure Ω) (π : ProbabilityMeasure E)
    (P : E → ProbabilityMeasure Ω) (X : K → Ω → ℝ) (u v : K → ℝ) :=
  ∫ e, ((energy (P e) (curve X u v 1) - energy μ (curve X u v 1)) -
    (energy (P e) (curve X u v 0) - energy μ (curve X u v 0))) ∂π.toMeasure

variable (μ : ProbabilityMeasure Ω) (π : ProbabilityMeasure E)
    (P : E → ProbabilityMeasure Ω) (hP : Measurable fun e => (P e).toMeasure)
    (hX : ∀ i, Continuous (X i))

include hP hX in
theorem joint (u v : K → ℝ) : Integrable
    (fun z : ℝ × E => total (P z.2) X u v z.1)
      ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod π.toMeasure) := by
  have hs (i : K) : Measurable fun z : (ℝ × E) × Ω => curve X u v z.1.1 i z.2 :=
    (((continuous_apply i).comp (amplitude_continuous u v)).measurable.comp
      measurable_fst.fst).mul ((hX i).measurable.comp measurable_snd)

  unfold total
  apply integrable_finsetSum
  intro i _
  have hm := measurable_risk (fun z : ℝ × E => P z.2) (hP.comp measurable_snd)
    (W := fun z => curve X u v z.1) hs (hX i).measurable
  obtain ⟨D, hd⟩ := compact_bound (hX i)
  refine Integrable.const_mul ?_ _
  exact Integrable.of_bound hm.aestronglyMeasurable (2 * (D*D)) (ae_of_all _ fun z =>
    risk_bound _ hd (fun j => continuous_const.mul (hX j)))

include hP hX in
theorem pointwise (u v : K → ℝ) (t : ℝ)
    (hm : μ.toMeasure = (⟨fun e => (P e).toMeasure, hP⟩ : Kernel E Ω) ∘ₘ π.toMeasure) :
    (∑ i, v i * extra μ π P X u v t i) =
      ∫ e, total μ X u v t - total (P e) X u v t ∂π.toMeasure := by
  have hs (i : K) : Continuous (curve X u v t i) := continuous_const.mul (hX i)
  have hi (i : K) := (risk_integrable π P hP hs (hX i)).const_mul (v i)
  have ht : Integrable (fun e => total (P e) X u v t) π.toMeasure :=
    integrable_finsetSum _ fun i _ => hi i
  rw [integral_sub (integrable_const _) ht, integral_const, probReal_univ, one_smul]
  unfold total
  rw [integral_finsetSum _ (fun i _ => hi i), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [extra, integral_gain μ π P hP hs (hX i) hm, integral_const_mul, mul_sub]


include hP hX in
theorem difference (u v : K → ℝ) : Integrable
    (fun z : ℝ × E => total μ X u v z.1 - total (P z.2) X u v z.1)
      ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod π.toMeasure) := by
  have ht : Integrable (total μ X u v) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (total_continuous μ hX u v).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  exact (ht.comp_fst π.toMeasure).sub (joint π P hP hX u v)

include hP hX in
theorem identity (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : μ.toMeasure = (⟨fun e => (P e).toMeasure, hP⟩ : Kernel E Ω) ∘ₘ π.toMeasure) :
    (∫ t in (0:ℝ)..1, ∑ i, v i * extra μ π P X u v t i) =
      2 * increment μ π P X u v := by
  have hi := difference μ π P hP hX u v
  simp_rw [pointwise μ π P hP hX u v _ hm]
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_integral_swap (f := fun t e => total μ X u v t - total (P e) X u v t) hi]
  rw [increment, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact integrate_difference μ hX (P e) hu hv


include hP hX in
theorem mask (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : μ.toMeasure = (⟨fun e => (P e).toMeasure, hP⟩ : Kernel E Ω) ∘ₘ π.toMeasure)
    {A : ℝ} (ha : 0 ≤ A) (w : K → ℝ) (hw : ∀ i, w i ≤ A * v i) :
    (∫⁻ t in Set.Icc (0:ℝ) 1, ENNReal.ofReal (∑ i, w i * extra μ π P X u v t i)) ≤
      ENNReal.ofReal (A * (2 * increment μ π P X u v)) := by
  let f := fun t => ∑ i, v i * extra μ π P X u v t i
  have hn (t : ℝ) (i : K) : 0 ≤ extra μ π P X u v t i :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hi : Integrable f (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    unfold f
    simp_rw [pointwise μ π P hP hX u v _ hm]
    exact (difference μ π P hP hX u v).integral_prod_left
  have ht (t : ℝ) : 0 ≤ A * f t :=
    mul_nonneg ha (sum_nonneg fun i _ => mul_nonneg (hv i) (hn t i))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← identity μ π P hP hX hu hv hm,
    intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hi.const_mul A) (ae_of_all _ ht)]
  refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
  dsimp only [f]
  rw [mul_sum]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (hw i) (hn t i)).trans_eq (mul_assoc _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
