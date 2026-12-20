module

public import ONModel3D.StatisticalMechanics.CenterPlane.Factor
public import ONModel3D.StatisticalMechanics.CenterPlane.PlaneChange
public import ONModel3D.StatisticalMechanics.CenterPlane.ConditionalGram
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The common conditional denominator in center-plane/short.md,
lines 46–56. The in-plane density is observed and strictly positive,
so it cancels pointwise on the common full-measure set. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory Filter

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {D : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem condExp_pos_of_continuous (U : Set Site) (F : C(SpinConfiguration N, ℝ))
    (hF : ∀ σ, 0 < F σ) :
    ∀ᵐ σ ∂μ.toMeasure, 0 < μ.toMeasure[⇑F | observed N U] σ := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure μ.toMeasure
  obtain ⟨τ, _, hτ⟩ := isCompact_univ.exists_isMinOn ⟨s, Set.mem_univ _⟩ F.continuous.continuousOn
  have h := condExp_mono (μ := μ.toMeasure) (m := observed N U) (integrable_const (F τ))
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (Eventually.of_forall fun σ => hτ (Set.mem_univ σ))
  rw [condExp_const (observed_le N U)] at h
  exact h.mono fun _ ht => (hF τ).trans_le ht

theorem condExp_changeWeight_factor (μ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ)
    (hD : (D : Set Site) ⊆ plane k) (g : Site → Rot N) :
    μ.toMeasure[⇑(changeWeight β D g) | observed N (plane k)] =ᵐ[μ.toMeasure]
      ⇑(flatWeight β k D g) * gram μ k (front β k D g) (front β k D g) := by
  let A := flatWeight β k D g
  let B := front β k D g * reflected k (front β k D g)
  have hm := measurable_observed A.continuous.measurable (depends_flatWeight β hD g)
  rw [changeWeight_factor β hD g]
  exact condExp_mul_of_stronglyMeasurable_left (f := ⇑A) (g := ⇑B) hm.stronglyMeasurable
    ((A * B).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (B.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem gram_front_eq (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (ha : AgreesOn μ.toMeasure ν.toMeasure (plane k))
    (hD : (D : Set Site) ⊆ plane k) (g : Site → Rot N) :
    gram μ k (front β k D g) (front β k D g) =ᵐ[μ.toMeasure]
      gram ν k (front β k D g) (front β k D g) := by
  let R := front β k D g
  have hf : Measurable[observed N (plane k)] (⇑(flatWeight β k D g)) :=
    measurable_observed (flatWeight β k D g).continuous.measurable (depends_flatWeight β hD g)
  have hc : Measurable[observed N (plane k)]
      (ν.toMeasure[⇑(changeWeight β D g) | observed N (plane k)]) :=
    stronglyMeasurable_condExp.measurable
  have hr : Measurable[observed N (plane k)] (gram ν k R R) :=
    stronglyMeasurable_condExp.measurable
  have ht := (ae_iff_of_agreesOn ha (measurableSet_eq_fun hc (hf.mul hr))).mpr
    (condExp_changeWeight_factor ν β hD g)
  have he := (condExp_changeWeight_factor μ β hD g).symm.trans
    ((condExp_changeWeight hg hs ha hD g).trans ht)
  exact he.mono fun σ hσ => mul_left_cancel₀ (flatWeight_pos β k D g σ).ne' hσ

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
