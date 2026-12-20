module

public import ONModel3D.StatisticalMechanics.Directional.Unique
public import ONModel3D.StatisticalMechanics.Directional.Summable
public import ONModel3D.StatisticalMechanics.Directional.Report
public import ONModel3D.StatisticalMechanics.Directional.Toll

/-! The prices are local functions of the record. For any initial spin
law, almost every record controls the influence of the exterior
exponentially on every fixed window, ising-ii/random.md, line 112. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem integrable_report (P : ProbabilityMeasure M.Record) {f : M.Record → ℝ}
    (hf : DependsOn f (B : Set Site)) : Integrable f P.toMeasure := by
  let : MeasurableSingletonClass (M.Word B) := ⟨M.word_singleton B⟩
  have he : f = (f ∘ M.extend B) ∘ M.word B :=
    funext fun z => hf fun i hi => (M.extend_word B z i hi).symm
  rw [he]
  exact Integrable.of_finite.comp_measurable (M.word_measurable B)

theorem integral_report (μ : ProbabilityMeasure (SpinConfiguration N)) {f : M.Record → ℝ}
    (hf : DependsOn f (B : Set Site)) :
    (∫ z, f z ∂(M.reports μ).toMeasure) = ∑ u, M.law B μ u * f (M.extend B u) := by
  refine Eq.trans ?_ (M.integral_word B μ (fun u => f (M.extend B u)))
  exact integral_congr_ae (ae_of_all _ fun z =>
    hf fun i hi => (M.extend_word B z i hi).symm)

theorem ae_regular (hb : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ∀ᵐ z ∂(M.reports μ).toMeasure, M.Regular z := by
  obtain ⟨C,c,_,hc,h⟩ := M.price_mean hb
  refine ae_all_iff.mpr fun S => ae_tendsto_of_integral_le_error
    (C := C) (S := S) hc (fun n z => M.price_nonneg hb (box n) S z)
    (fun n => M.integrable_report _ (M.price_depends (box n) S)) ?_
  intro n
  rw [M.integral_report μ (M.price_depends (box n) S)]
  exact M.law_average _ _ _ (fun x z => h x _ _ z)

theorem ae_exponential (hb : 0 ≤ β) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : ProbabilityMeasure (SpinConfiguration N),
      ∀ᵐ z ∂(M.reports μ).toMeasure, ∀ S : Finset Site, ∀ᶠ n : ℕ in atTop,
        M.charge (box n) S z ≤ Real.exp (-c * n) := by
  obtain ⟨C,c,_,hc,h⟩ := M.charge_mean hb
  refine ⟨c/2,half_pos hc,?_⟩
  intro μ
  refine ae_all_iff.mpr fun S => ae_exp_of_integral_le_error
    (C := C) (S := S) hc (fun n z => M.charge_nonneg hb (box n) S z)
    (fun n => M.integrable_report _ (M.charge_depends (box n) S)) ?_
  intro n
  rw [M.integral_report μ (M.charge_depends (box n) S)]
  exact M.law_average _ _ _ (fun x z => h x _ _ z)

theorem integral_post (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    (G : C(SpinConfiguration N,ℝ)) :
    (∫ z, ∫ σ, G σ ∂(M.post B μ z).law.toMeasure ∂(M.reports μ).toMeasure) =
      ∫ σ, G σ ∂μ.toMeasure := by
  refine Eq.trans (M.integral_report μ (B := B) (f := fun z =>
    ∫ σ, G σ ∂(M.post B μ z).law.toMeasure) ?_) (M.total_expectation B μ G.continuous)
  intro z w hw
  exact congrArg (fun ρ : ProbabilityMeasure (SpinConfiguration N) =>
    ∫ σ, G σ ∂ρ.toMeasure) (M.post_depends B μ hw)

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
