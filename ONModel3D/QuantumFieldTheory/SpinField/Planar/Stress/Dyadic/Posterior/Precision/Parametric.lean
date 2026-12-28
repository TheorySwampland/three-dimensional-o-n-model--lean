module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision

public import Mathlib.Probability.Kernel.Composition.Prod

/-! Measurability in the prior, signals and precision parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω E K I J : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype K] [Fintype I] [Fintype J]

theorem measurable_post_family (μ : E → ProbabilityMeasure Ω)
    (hμ : Measurable fun p => (μ p).toMeasure) {S : E → K → Ω → ℝ} {X : E → Ω → ℝ}
    (hs : ∀ i, Measurable fun z : E × Ω => S z.1 i z.2)
    (hx : Measurable (Function.uncurry X)) {y : E → K → ℝ} (hy : Measurable y) :
    Measurable fun p => ∫ x, X p x ∂post (μ p) (S p) (y p) := by
  let κ : Kernel E Ω := ⟨fun p => (μ p).toMeasure, hμ⟩
  have hk : IsMarkovKernel κ := ⟨fun p => (μ p).property⟩
  have hu (p i) : Measurable (S p i) := (hs i).comp measurable_prodMk_left
  have hl : Measurable fun z : E × Ω => likelihood (S z.1) (y z.1) z.2 := by
    unfold likelihood
    exact ((Finset.measurable_fun_sum _ (fun i _ =>
      ((((measurable_pi_apply i).comp hy).comp measurable_fst).sub (hs i)).pow_const 2)
        ).neg.div_const _).exp
  simp_rw [fun p => integral_post (μ p) (hu p) (y p) (X p)]
  exact ((hx.mul hl).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable.div
    (hl.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem measurable_mean_family (μ : E → ProbabilityMeasure Ω)
    (hμ : Measurable fun p => (μ p).toMeasure) {S : E → K → Ω → ℝ} {X : E → Ω → ℝ}
    (hs : ∀ i, Measurable fun z : E × Ω => S z.1 i z.2)
    (hx : Measurable (Function.uncurry X)) :
    Measurable fun z : E × Sample Ω K => mean (μ z.1) (S z.1) (X z.1) z.2 := by
  have hy : Measurable (fun z : E × Sample Ω K => report (S z.1) z.2) := by
    refine Measurable.of_eval fun i => ?_
    simp only [report_apply]
    exact ((hs i).comp (measurable_fst.prodMk measurable_snd.fst)).add
      ((measurable_pi_apply i).comp measurable_snd.snd)
  exact measurable_post_family (E := E × Sample Ω K) (fun z => μ z.1) (hμ.comp measurable_fst)
    (S := fun z => S z.1) (X := fun z => X z.1)
    (fun i => (hs i).comp (measurable_fst.fst.prodMk measurable_snd))
    (hx.comp (measurable_fst.fst.prodMk measurable_snd)) hy

theorem measurable_cross_family (μ : E → ProbabilityMeasure Ω)
    (hμ : Measurable fun p => (μ p).toMeasure) {S : E → K → Ω → ℝ} {X Y : E → Ω → ℝ}
    (hs : ∀ i, Measurable fun z : E × Ω => S z.1 i z.2)
    (hx : Measurable (Function.uncurry X)) (hy : Measurable (Function.uncurry Y)) :
    Measurable fun p => cross (μ p) (S p) (X p) (Y p) := by
  let κ : Kernel E Ω := ⟨fun p => (μ p).toMeasure, hμ⟩
  have hk : IsMarkovKernel κ := ⟨fun p => (μ p).property⟩
  have hxy := measurable_mean_family μ hμ hs (X := fun p => X p * Y p) (hx.mul hy)
  have hc : Measurable (fun z : E × Sample Ω K => cov (μ z.1) (S z.1) (X z.1) (Y z.1) z.2) :=
    hxy.sub ((measurable_mean_family μ hμ hs hx).mul (measurable_mean_family μ hμ hs hy))
  have hm := ((hc.pow_const 2).stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.prod (Kernel.const E (Heat.noise K)))).measurable
  simp only [Kernel.prod_apply, Kernel.const_apply] at hm
  exact hm

theorem measurable_total_family (μ : E → ProbabilityMeasure Ω)
    (hμ : Measurable fun p => (μ p).toMeasure) {A : E → I → Ω → ℝ} {B : E → J → Ω → ℝ}
    (ha : ∀ i, Measurable fun z : E × Ω => A z.1 i z.2)
    (hb : ∀ j, Measurable fun z : E × Ω => B z.1 j z.2)
    {h k : E → ℝ} (hh : Measurable h) (hk : Measurable k) :
    Measurable fun p => total (μ p) (A p) (B p) (h p) (k p) := by
  let S := fun p => two (A p) (B p) (h p) (k p)
  have hs (u : I ⊕ J) : Measurable fun z : E × Ω => S z.1 u z.2 := by
    cases u with
    | inl i => exact (hh.sqrt.comp measurable_fst).mul (ha i)
    | inr j => exact (hk.sqrt.comp measurable_fst).mul (hb j)
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    measurable_cross_family μ hμ hs (X := fun p => A p i) (Y := fun p => B p j) (ha i) (hb j)

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

theorem measurable_cross (μ : E → ProbabilityMeasure Ω)
    (hμ : Measurable fun p => (μ p).toMeasure) {S : K → Ω → ℝ} {X Y : Ω → ℝ}
    (hS : ∀ i, Continuous (S i)) (hX : Continuous X) (hY : Continuous Y) :
    Measurable fun p => cross (μ p) S X Y :=
  measurable_cross_family μ hμ (S := fun _ => S) (X := fun _ => X) (Y := fun _ => Y)
    (fun i => (hS i).measurable.comp measurable_snd)
    (hX.measurable.comp measurable_snd) (hY.measurable.comp measurable_snd)

theorem measurable_total (μ : E → ProbabilityMeasure Ω)
    (hμ : Measurable fun p => (μ p).toMeasure) {A : I → Ω → ℝ} {B : J → Ω → ℝ}
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (h k : ℝ) :
    Measurable fun p => total (μ p) A B h k :=
  measurable_total_family μ hμ (A := fun _ => A) (B := fun _ => B)
    (fun i => (hA i).measurable.comp measurable_snd)
    (fun j => (hB j).measurable.comp measurable_snd)
    (h := fun _ => h) (k := fun _ => k) measurable_const measurable_const

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
