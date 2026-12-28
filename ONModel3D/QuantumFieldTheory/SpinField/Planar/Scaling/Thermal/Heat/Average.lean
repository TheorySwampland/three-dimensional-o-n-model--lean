module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Leg
import Mathlib.MeasureTheory.Integral.Prod

/-! Interchanging the lattice state and the point integrals. A countable
family of bounded spin observables suffices. This step works with signed
windows, at every individual positive mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory QFTInfra.Foundation
open Infrared (Dipole center sample)

theorem swap {U I : Type} [MeasureSpace U] [SFinite (volume : Measure U)]
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (ν : State) {f : U → ℝ} (hf : Integrable f) {p : U → I} (hp : Measurable p)
    {k : I → SpinConfiguration 2 → ℝ} (hc : ∀ i, Continuous (k i)) {B : ℝ}
    (hb : ∀ i σ, |k i σ| ≤ B) :
    (∫ σ, ∫ u, f u * k (p u) σ ∂volume ∂ν.toMeasure) =
      ∫ u, f u * (∫ σ, k (p u) σ ∂ν.toMeasure) := by
  have hm : Measurable (fun z : SpinConfiguration 2 × I => k z.2 z.1) :=
    measurable_from_prod_countable_left fun i => (hc i).measurable
  have hi : Integrable (fun z : SpinConfiguration 2 × U => f z.2 * k (p z.2) z.1)
      (ν.toMeasure.prod volume) := by
    have hj := (hm.comp (measurable_fst.prodMk (hp.comp measurable_snd))).aestronglyMeasurable
      (μ := ν.toMeasure.prod volume)
    refine (hf.abs.mul_const B |>.comp_snd ν.toMeasure).mono'
      ((hf.comp_snd ν.toMeasure).1.mul hj) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)
  rw [integral_integral_swap (f := fun σ u => f u * k (p u) σ) hi]
  exact integral_congr_ae (Eventually.of_forall fun u => integral_const_mul _ _)

variable {S : LatticeFamily} {a : Spacing}

def centered (ν : State) (p : Pair) (σ : SpinConfiguration 2) : ℝ :=
  realPair p σ - ∫ η, realPair p η ∂ν.toMeasure

theorem mean_le (ν : State) (p : Pair) :
    |∫ η, realPair p η ∂ν.toMeasure| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) ?_).trans_eq ?_
  · filter_upwards with η
    exact (Real.norm_eq_abs _).trans_le (realPair_le p η)
  · simp

theorem centered_le (ν : State) (p : Pair) (σ : SpinConfiguration 2) :
    |centered ν p σ| ≤ 2 := by
  exact (abs_sub _ _).trans
    ((add_le_add (realPair_le p σ) (mean_le ν p)).trans_eq (by norm_num))

theorem center_eq (ν : State) (hS : IsRawField S) (z : UnitFn) (r : Spacing)
    (ha : (mesh a r).val ≤ 1) (H : Dipole) (σ : SpinConfiguration 2) :
    center ν (sample hS z a (H.scale r.val)) σ = (z a).val ^ 2 *
      ∫ u, test (mesh a r) H u * centered ν (index (mesh a r) u) σ := by
  let b := mesh a r
  have hf := integrable_test ha H
  have hm (k : Pair → ℝ) (hk : ∀ i, |k i| ≤ 1) :
      Integrable (fun u => test b H u * k (index b u)) := by
    refine hf.abs.mono' (hf.1.mul (((measurable_of_countable k).comp
      (measurable_index b)).aestronglyMeasurable)) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hk _)
  simp only [center, ContinuousMap.sub_apply, ContinuousMap.const_apply, sample_eq hS z r ha,
    centered, mul_sub]
  rw [integral_const_mul, swap ν hf (measurable_index b) continuous_realPair realPair_le,
    integral_sub (hm _ (fun p => realPair_le p σ)) (hm _ (mean_le ν)), mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
