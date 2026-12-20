module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceWindow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Limit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Two independent currents converge on each pair of fixed windows.
Any additional probability law depending only on these counts, including
the uniform numbering, preserves convergence of bounded observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {B D : Type} [Fintype B] [Fintype D] {β C : ℝ}
  {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}

theorem integral_pair_sample (μ ν : ProbabilityMeasure Counts)
    (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow)
    {F : (B → ℕ) × (D → ℕ) → ℝ} (hF : ∀ m, ‖F m‖ ≤ C) :
    (∫ p, F (sample j p.1,sample k p.2) ∂μ.toMeasure.prod ν.toMeasure) =
      ∑' m : (B → ℕ) × (D → ℕ), μ.toMeasure.real (observation j m.1) *
        ν.toMeasure.real (observation k m.2) * F m := by
  let P := Prod.map (sample j) (sample k)
  let ρ := μ.toMeasure.prod ν.toMeasure
  have hm : Measurable P := (measurable_sample j).prodMap (measurable_sample k)
  have hi : Integrable F (ρ.map P) :=
    (integrable_const C).mono' (measurable_of_countable F).aestronglyMeasurable
      (Eventually.of_forall hF)
  change (∫ p, F (P p) ∂ρ) = _
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable,integral_countable hi]
  apply tsum_congr
  rintro ⟨a,b⟩
  have he : P ⁻¹' {(a,b)} = observation j a ×ˢ observation k b := by
    ext p
    change (sample j p.1,sample k p.2) = (a,b) ↔ sample j p.1 = a ∧ sample k p.2 = b
    rw [Prod.mk.injEq]
  have hp : (ρ.map P).real {(a,b)} =
      μ.toMeasure.real (observation j a) * ν.toMeasure.real (observation k b) := by
    rw [measureReal_def,Measure.map_apply hm (measurableSet_singleton _),he]
    exact measureReal_prod_prod _ _
  rw [hp,smul_eq_mul]

theorem tendsto_pair_sample_integral (c d : Colour) (hβ : 0 ≤ β)
    (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow)
    {F : (B → ℕ) × (D → ℕ) → ℝ} (hF : ∀ m, ‖F m‖ ≤ C)
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => ∫ p, F (sample j p.1,sample k p.2)
      ∂(volume c hβ (Ω i)).toMeasure.prod (volume d hβ (Ω i)).toMeasure) l
      (𝓝 (∫ p, F (sample j p.1,sample k p.2)
        ∂(limitLaw c hβ).toMeasure.prod (limitLaw d hβ).toMeasure)) := by
  let A : B → ℝ := fun _ => β/2
  let H : D → ℝ := fun _ => β/2
  have ha : 0 ≤ weight A := weight_nonneg (fun _ => div_nonneg hβ zero_le_two)
  have hh : 0 ≤ weight H := weight_nonneg (fun _ => div_nonneg hβ zero_le_two)
  have hs := (summable_weight A).mul_of_nonneg (summable_weight H) ha hh
  simp only [integral_pair_sample _ _ j k hF,limitLaw_probability]
  apply tendsto_tsum_of_dominated_convergence (hs.mul_right C)
  · intro m
    exact ((tendsto_probability c hβ j m.1 hΩ).mul
      (tendsto_probability d hβ k m.2 hΩ)).mul_const _
  filter_upwards [hΩ (sites j),hΩ (sites k)] with i hi hj m
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
  exact mul_le_mul
    (mul_le_mul (volume_probability_le c hβ j hi m.1) (volume_probability_le d hβ k hj m.2)
      measureReal_nonneg (ha _)) (hF m) (norm_nonneg _) (mul_nonneg (ha _) (hh _))

theorem tendsto_local_pair_integral (c d : Colour) (hβ : 0 ≤ β) (S T : Finset LatticeArrow)
    {F : Counts × Counts → ℝ} (hF : ∀ p, ‖F p‖ ≤ C)
    (hs : ∀ p q : Counts × Counts, (∀ a ∈ S, p.1 a = q.1 a) →
      (∀ a ∈ T, p.2 a = q.2 a) → F p = F q)
    (hΩ : ∀ U : Finset Site, ∀ᶠ i in l, U ⊆ Ω i) :
    Tendsto (fun i => ∫ p, F p
      ∂(volume c hβ (Ω i)).toMeasure.prod (volume d hβ (Ω i)).toMeasure) l
      (𝓝 (∫ p, F p ∂(limitLaw c hβ).toMeasure.prod (limitLaw d hβ).toMeasure)) := by
  let G := fun m : (↥S → ℕ) × (↥T → ℕ) => F (pad (arrows S) m.1,pad (arrows T) m.2)
  have hg : ∀ m, ‖G m‖ ≤ C := fun _ => hF _
  have he (p : Counts × Counts) :
      G (sample (arrows S) p.1,sample (arrows T) p.2) = F p := by
    apply hs
    · exact fun a ha => pad_apply (arrows S) _ ⟨a,ha⟩
    · exact fun a ha => pad_apply (arrows T) _ ⟨a,ha⟩
  simpa only [he] using tendsto_pair_sample_integral c d hβ (arrows S) (arrows T) hg hΩ

variable {Y : Type*} [MeasurableSpace Y]

private theorem integral_pair_kernel (μ ν : ProbabilityMeasure Counts)
    (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow)
    (K : (B → ℕ) × (D → ℕ) → ProbabilityMeasure Y)
    {F : Y → ℝ} (hm : Measurable F) (hF : ∀ y, ‖F y‖ ≤ C) :
    (∫ y, F y ∂(μ.toMeasure.prod ν.toMeasure).bind
      (fun p => (K (sample j p.1,sample k p.2)).toMeasure)) =
    ∫ p, ∫ y, F y ∂(K (sample j p.1,sample k p.2)).toMeasure
      ∂μ.toMeasure.prod ν.toMeasure := by
  let κ : Kernel (Counts × Counts) Y :=
    ⟨fun p => (K (sample j p.1,sample k p.2)).toMeasure,
      (measurable_of_countable (fun m => (K m).toMeasure)).comp
        ((measurable_sample j).prodMap (measurable_sample k))⟩
  let ρ := μ.toMeasure.prod ν.toMeasure
  have : IsProbabilityMeasure (ρ.bind κ) :=
    isProbabilityMeasure_bind κ.measurable.aemeasurable
      (Eventually.of_forall fun p => (K (sample j p.1,sample k p.2)).property)
  have hi : Integrable F (ρ.bind κ) :=
    (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall hF)
  exact Kernel.integral_comp (a := ()) (κ := Kernel.const Unit ρ) (η := κ) (f := F) hi

theorem tendsto_pair_kernel_integral (c d : Colour) (hβ : 0 ≤ β)
    (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow)
    (K : (B → ℕ) × (D → ℕ) → ProbabilityMeasure Y)
    {F : Y → ℝ} (hm : Measurable F) (hF : ∀ y, ‖F y‖ ≤ C)
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => ∫ y, F y
      ∂((volume c hβ (Ω i)).toMeasure.prod (volume d hβ (Ω i)).toMeasure).bind
        (fun p => (K (sample j p.1,sample k p.2)).toMeasure)) l
      (𝓝 (∫ y, F y ∂((limitLaw c hβ).toMeasure.prod (limitLaw d hβ).toMeasure).bind
        (fun p => (K (sample j p.1,sample k p.2)).toMeasure))) := by
  let G := fun m => ∫ y, F y ∂(K m).toMeasure
  have hg (m) : ‖G m‖ ≤ C :=
    (norm_integral_le_of_norm_le_const (μ := (K m).toMeasure) (f := F)
      (Eventually.of_forall hF)).trans_eq (by rw [probReal_univ,mul_one])
  simp only [integral_pair_kernel _ _ j k K hm hF]
  exact tendsto_pair_sample_integral c d hβ j k hg hΩ

namespace Label

theorem tendsto_drawBox_integral (hβ : 0 ≤ β) (j : B ↪ LatticeBond)
    {F : (B → BondTape) → ℝ} (hF : ∀ u, ‖F u‖ ≤ C)
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => ∫ u, F u
      ∂((volume .red hβ (Ω i)).toMeasure.prod (volume .blue hβ (Ω i)).toMeasure).bind
        (fun p => (drawBox (joint p.1 p.2 ∘ j)).toMeasure)) l
      (𝓝 (∫ u, F u ∂((limitLaw .red hβ).toMeasure.prod (limitLaw .blue hβ).toMeasure).bind
        (fun p => (drawBox (joint p.1 p.2 ∘ j)).toMeasure))) := by
  let a : Arrow B ↪ LatticeArrow := j.prodMap (Function.Embedding.refl Bool)
  let K := fun m : (Arrow B → ℕ) × (Arrow B → ℕ) => drawBox (joint m.1 m.2)
  have he (p : Counts × Counts) :
      K (sample a p.1,sample a p.2) = drawBox (joint p.1 p.2 ∘ j) := by
    apply congrArg drawBox
    funext i z
    rcases z with ⟨c,b⟩
    cases c <;> rfl
  simpa only [he] using tendsto_pair_kernel_integral .red .blue hβ a a K
    (measurable_of_countable F) hF hΩ

theorem tendsto_drawBox_real (hβ : 0 ≤ β) (j : B ↪ LatticeBond) (s : Set (B → BondTape))
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i =>
      (((volume .red hβ (Ω i)).toMeasure.prod (volume .blue hβ (Ω i)).toMeasure).bind
        (fun p => (drawBox (joint p.1 p.2 ∘ j)).toMeasure)).real s) l
      (𝓝 ((((limitLaw .red hβ).toMeasure.prod (limitLaw .blue hβ).toMeasure).bind
        (fun p => (drawBox (joint p.1 p.2 ∘ j)).toMeasure)).real s)) := by
  have hs : ∀ u, ‖s.indicator (1 : (B → BondTape) → ℝ) u‖ ≤ 1 := by
    intro u
    by_cases h : u ∈ s <;> simp [h]
  simpa only [integral_indicator_one (Set.to_countable s).measurableSet] using
    tendsto_drawBox_integral hβ j hs hΩ

end Label

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
