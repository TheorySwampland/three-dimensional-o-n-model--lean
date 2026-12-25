module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Base facts on `look`, the conditional mean given the outer projections at a fixed
set of sites: continuity, bounds, the tower property and the convexity consequences.
See research/critical-state/work/moderate.md, section 三, item 1. Sets which depend on
the configuration are treated in Record/Adapt.lean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {I : Type} [DecidableEq I] {N : ℕ+} {a b : Fin N} (hab : a ≠ b)

/-- A reading which depends only on the outer projections at the sites of `S`. -/
def Known (a b : Fin N) (S : Finset I) (G : (I → Spin N) → ℝ) : Prop :=
  ∀ σ τ : I → Spin N, (∀ i ∈ S, spinProj a b (σ i) = spinProj a b (τ i)) → G τ = G σ

omit [DecidableEq I] in
theorem Known.mono {S S' : Finset I} {G : (I → Spin N) → ℝ} (h : Known a b S G) (hs : S ⊆ S') :
    Known a b S' G := fun σ τ he => h σ τ fun i hi => he i (hs hi)

theorem spinProj_graft {S : Finset I} {i : I} (hi : i ∈ S) (σ η : I → Spin N) (x : I → Circle) :
    spinProj a b (graft hab S σ η x i) = spinProj a b (σ i) := by
  rw [graft, ite_eq_left hi, spinProj_joinSpin]

theorem Known.graft {S : Finset I} {G : (I → Spin N) → ℝ} (h : Known a b S G)
    (σ η : I → Spin N) (x : I → Circle) : G (graft hab S σ η x) = G σ :=
  h σ _ fun _ hi => (spinProj_graft hab hi σ η x).symm

theorem graft_congr {S : Finset I} {σ τ : I → Spin N}
    (h : ∀ i ∈ S, spinProj a b (σ i) = spinProj a b (τ i)) (η : I → Spin N) (x : I → Circle) :
    graft hab S τ η x = graft hab S σ η x := by
  funext i
  by_cases hi : i ∈ S
  · simp only [Moderate.graft, ite_eq_left hi, h i hi]
  · simp only [Moderate.graft, ite_eq_right hi]

theorem continuous_graft (S : Finset I) :
    Continuous fun p : (I → Spin N) × (I → Spin N) × (I → Circle) =>
      graft hab S p.1 p.2.1 p.2.2 := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ S
  · simp only [Moderate.graft, ite_eq_left hi]
    exact (continuous_joinSpin hab).comp (((continuous_spinProj a b).comp
      ((continuous_apply i).comp continuous_fst)).prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
  · simp only [Moderate.graft, ite_eq_right hi]
    exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)

variable [Fintype I]

/-- The reference law of the fresh spins and the fresh angles. -/
abbrev fresh (I : Type) [Fintype I] (N : ℕ+) : Measure ((I → Spin N) × (I → Circle)) :=
  (prior I N).prod (XY.product I)

/-- The density of the outer projections at the sites of `S`. -/
def weight (H : (I → Spin N) → ℝ) (S : Finset I) (σ : I → Spin N) : ℝ :=
  ∫ q, Real.exp (H (graft hab S σ q.1 q.2)) ∂fresh I N

variable {H F G : (I → Spin N) → ℝ} {S S' : Finset I}

theorem known_look : Known a b S (look hab H F S) := fun σ τ h => by
  simp only [look, graft_congr hab h]

theorem known_weight : Known a b S (weight hab H S) := fun σ τ h => by
  simp only [weight, graft_congr hab h]

omit [Fintype I] in
theorem continuous_section (hF : Continuous F) (S : Finset I) (σ : I → Spin N) :
    Continuous fun q : (I → Spin N) × (I → Circle) => F (graft hab S σ q.1 q.2) := by
  have h : Continuous fun q : (I → Spin N) × (I → Circle) => (σ, q) :=
    continuous_const.prodMk continuous_id
  have h' := (continuous_graft hab S).comp h
  exact hF.comp h'

theorem integrable_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem weight_pos (hH : Continuous H) (σ : I → Spin N) : 0 < weight hab H S σ :=
  integral_exp_pos (integrable_continuous (continuous_section hab hH S σ).rexp)

theorem continuous_average (hF : Continuous F) (S : Finset I) :
    Continuous fun σ => ∫ q, F (graft hab S σ q.1 q.2) ∂fresh I N := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := fresh I N)
      (f := fun σ q => F (graft hab S σ q.1 q.2)) (hF.comp (continuous_graft hab S)) isCompact_univ

theorem continuous_weight (hH : Continuous H) : Continuous (weight hab H S) :=
  continuous_average hab hH.rexp S

theorem continuous_look (hH : Continuous H) (hF : Continuous F) :
    Continuous (look hab H F S) :=
  (continuous_average hab (hF.mul hH.rexp) S).div (continuous_weight hab hH)
    fun σ => (weight_pos hab hH σ).ne'

theorem look_mul_weight (hH : Continuous H) (σ : I → Spin N) :
    look hab H F S σ * weight hab H S σ =
      ∫ q, F (graft hab S σ q.1 q.2) * Real.exp (H (graft hab S σ q.1 q.2)) ∂fresh I N :=
  div_mul_cancel₀ _ (weight_pos hab hH σ).ne'

/-- The conditional mean is the mean for a tilted probability law. -/
theorem look_eq_tilted (σ : I → Spin N) : look hab H F S σ =
    ∫ q, F (graft hab S σ q.1 q.2)
      ∂(fresh I N).tilted fun q => H (graft hab S σ q.1 q.2) := by
  rw [integral_tilted, look, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [smul_eq_mul]
  ring

/-- Conditional Jensen inequality at every configuration. -/
theorem convex_look_le (hH : Continuous H) (hF : Continuous F) {φ : ℝ → ℝ}
    (hc : ConvexOn ℝ Set.univ φ) (hφ : Continuous φ) (σ : I → Spin N) :
    φ (look hab H F S σ) ≤ look hab H (fun τ => φ (F τ)) S σ := by
  have := isProbabilityMeasure_tilted (integrable_continuous (μ := fresh I N)
    (continuous_section hab hH S σ).rexp)
  rw [look_eq_tilted, look_eq_tilted]
  exact hc.map_integral_le hφ.continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (integrable_continuous (continuous_section hab hF S σ))
    (integrable_continuous (continuous_section hab (hφ.comp hF) S σ))

theorem abs_look_le (hH : Continuous H) (hF : Continuous F) {M : ℝ} (hM : ∀ σ, |F σ| ≤ M)
    (σ : I → Spin N) : |look hab H F S σ| ≤ M := by
  have := isProbabilityMeasure_tilted (integrable_continuous (μ := fresh I N)
    (continuous_section hab hH S σ).rexp)
  rw [look_eq_tilted]
  refine (abs_integral_le_integral_abs).trans ((integral_mono
    (integrable_continuous (continuous_section hab hF S σ).abs) (integrable_const M)
      fun q => hM _).trans (by simp))

theorem look_add (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) (σ : I → Spin N) :
    look hab H (fun τ => F τ + G τ) S σ = look hab H F S σ + look hab H G S σ := by
  have := isProbabilityMeasure_tilted (integrable_continuous (μ := fresh I N)
    (continuous_section hab hH S σ).rexp)
  simp only [look_eq_tilted]
  exact integral_add (integrable_continuous (continuous_section hab hF S σ))
    (integrable_continuous (continuous_section hab hG S σ))

theorem look_const_mul (c : ℝ) (σ : I → Spin N) :
    look hab H (fun τ => c * F τ) S σ = c * look hab H F S σ := by
  simp only [look, mul_assoc, integral_const_mul, mul_div_assoc]

theorem look_const (hH : Continuous H) (c : ℝ) (σ : I → Spin N) :
    look hab H (fun _ => c) S σ = c := by
  have := isProbabilityMeasure_tilted (integrable_continuous (μ := fresh I N)
    (continuous_section hab hH S σ).rexp)
  simp [look_eq_tilted]

instance prior_probability (I : Type) [Fintype I] (N : ℕ+) : IsProbabilityMeasure (prior I N) :=
  Measure.pi.instIsProbabilityMeasure _

instance product_probability (I : Type) [Fintype I] : IsProbabilityMeasure (XY.product I) :=
  Measure.pi.instIsProbabilityMeasure _

instance (priority := high) prior_sfinite (I : Type) [Fintype I] (N : ℕ+) : SFinite (prior I N) :=
  @instSFiniteOfSigmaFinite _ _ _ inferInstance

instance (priority := high) product_sfinite (I : Type) [Fintype I] : SFinite (XY.product I) :=
  @instSFiniteOfSigmaFinite _ _ _ inferInstance

instance (priority := high) fresh_sfinite (I : Type) [Fintype I] (N : ℕ+) : SFinite (fresh I N) :=
  Measure.prod.instSFinite

/-- Resampling the angles at `S` and all spins outside `S` keeps the reference law. -/
theorem graft_preserving (S : Finset I) :
    MeasurePreserving (fun p : (I → Spin N) × (I → Spin N) × (I → Circle) =>
      graft hab S p.1 p.2.1 p.2.2) ((prior I N).prod (fresh I N)) (prior I N) := by
  have h1 (i : I) : MeasurePreserving (fun p : Spin N × Spin N × Circle =>
      if i ∈ S then joinSpin hab (spinProj a b p.1, p.2.2) else p.2.1)
      ((sphereLaw N).prod ((sphereLaw N).prod XY.uniform)) (sphereLaw N) := by
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      exact (joinSpin_preserving hab).comp
        ((spinProj_preserving hab).prod measurePreserving_snd)
    · simp only [ite_eq_right hi]
      exact measurePreserving_fst.comp measurePreserving_snd
  have h2 := measurePreserving_pi (fun _ : I => (sphereLaw N).prod ((sphereLaw N).prod XY.uniform))
    (fun _ => sphereLaw N) h1
  have h3 := (measurePreserving_arrowProdEquivProdArrow (Spin N) (Spin N × Circle) I
    (fun _ => sphereLaw N) (fun _ => (sphereLaw N).prod XY.uniform)).symm _
  have h4 := (measurePreserving_arrowProdEquivProdArrow (Spin N) Circle I
    (fun _ => sphereLaw N) (fun _ => XY.uniform)).symm _
  have h5 := (MeasurePreserving.id (prior I N)).prod h4
  have h6 := h2.comp (h3.comp h5)
  have h7 : (fun p : (I → Spin N) × (I → Spin N) × (I → Circle) => graft hab S p.1 p.2.1 p.2.2) =
      (fun (q : I → Spin N × Spin N × Circle) i =>
        if i ∈ S then joinSpin hab (spinProj a b (q i).1, (q i).2.2) else (q i).2.1) ∘
      fun p i => (p.1 i, p.2.1 i, p.2.2 i) := rfl
  rw [h7]
  exact h6

theorem integral_graft (S : Finset I) {Φ : (I → Spin N) → ℝ} (hm : Measurable Φ) {M : ℝ}
    (hM : ∀ σ, |Φ σ| ≤ M) : (∫ σ, Φ σ ∂prior I N) =
      ∫ σ, ∫ q, Φ (graft hab S σ q.1 q.2) ∂fresh I N ∂prior I N := by
  have hg := graft_preserving (I := I) hab S
  have hi : Integrable (fun p : (I → Spin N) × (I → Spin N) × (I → Circle) =>
      Φ (graft hab S p.1 p.2.1 p.2.2)) ((prior I N).prod (fresh I N)) :=
    Integrable.of_bound (hm.comp hg.measurable).aestronglyMeasurable M (ae_of_all _ fun p => hM _)
  have h1 := integral_prod _ hi
  have h2 := integral_map (μ := (prior I N).prod (fresh I N)) hg.measurable.aemeasurable
    (f := Φ) hm.aestronglyMeasurable
  rw [hg.map_eq] at h2
  exact h2.trans h1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
