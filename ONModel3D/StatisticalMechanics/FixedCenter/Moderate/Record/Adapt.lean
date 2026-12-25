module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Tower

/-! The tower property and the convexity comparison for read sets which depend on the
configuration, see research/critical-state/work/moderate.md, section 三, item 1. A read set
`R` has to be `Adapted` and every level set `{σ | R σ = S}` has to be measurable
(`Levels R`). Adaptedness alone does not give measurability. The sets `visited` satisfy
both, see Record/Visit.lean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {I : Type} [DecidableEq I] [Fintype I] {N : ℕ+} {a b : Fin N} (hab : a ≠ b)
  {H F G : (I → Spin N) → ℝ} {S S' : Finset I} {R : (I → Spin N) → Finset I}

/-- The level sets of a family of read sets are measurable. -/
def Levels (R : (I → Spin N) → Finset I) : Prop := ∀ S, MeasurableSet {σ | R σ = S}

/-- The indicator of a level set. -/
def level (R : (I → Spin N) → Finset I) (S : Finset I) (σ : I → Spin N) : ℝ :=
  if R σ = S then 1 else 0

omit [Fintype I] in
theorem level_nonneg (σ : I → Spin N) : 0 ≤ level R S σ := by
  rw [level]
  split_ifs <;> norm_num

omit [Fintype I] in
theorem abs_level_le (σ : I → Spin N) : |level R S σ| ≤ 1 := by
  rw [level]
  split_ifs <;> norm_num

omit [Fintype I] in
theorem measurable_level (h : Levels R) (S : Finset I) : Measurable (level R S) :=
  Measurable.ite (h S) measurable_const measurable_const

omit [Fintype I] in
theorem known_level (h : Adapted a b R) (S : Finset I) : Known a b S (level R S) := fun σ τ he => by
  have hi : R τ = S ↔ R σ = S := by
    constructor <;> intro hs
    · exact (h τ σ fun i hi => (he i (hs ▸ hi)).symm).trans hs
    · exact (h σ τ fun i hi => he i (hs ▸ hi)).trans hs
  simp only [level, hi]

omit [Fintype I] in
theorem known_level_mul (h : Adapted a b R) (S : Finset I)
    (hG : ∀ σ τ : I → Spin N, (∀ i ∈ R σ, spinProj a b (σ i) = spinProj a b (τ i)) → G τ = G σ) :
    Known a b S fun σ => level R S σ * G σ := fun σ τ he => by
  by_cases hs : R σ = S
  · exact congrArg₂ (· * ·) (known_level h S σ τ he) (hG σ τ fun i hi => he i (hs ▸ hi))
  · have h1 : level R S σ = 0 := ite_eq_right hs
    simp only [known_level h S σ τ he, h1, zero_mul]

theorem level_sum (Φ : Finset I → (I → Spin N) → ℝ) (σ : I → Spin N) :
    Φ (R σ) σ = ∑ S, level R S σ * Φ S σ := by
  simp only [level, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype I] in
theorem abs_level_mul_le {K : (I → Spin N) → ℝ} {M : ℝ} (hM : ∀ σ, |K σ| ≤ M) (σ : I → Spin N) :
    |level R S σ * K σ| ≤ M := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_level_le σ)).trans (hM σ)

/-- The mean of a family of readings which is evaluated at the read set. -/
theorem mean_level_sum (hH : Continuous H) (h : Levels R) {Φ : Finset I → (I → Spin N) → ℝ}
    (hm : ∀ S, Measurable (Φ S)) {M : Finset I → ℝ} (hM : ∀ S σ, |Φ S σ| ≤ M S) :
    mean H (fun σ => Φ (R σ) σ) = ∑ S, mean H fun σ => level R S σ * Φ S σ := by
  have := law_probability (N := N) hH
  simp only [level_sum Φ, mean_eq_integral]
  exact integral_finsetSum _ fun S _ => Integrable.of_bound
    ((measurable_level h S).mul (hm S)).aestronglyMeasurable (M S)
      (ae_of_all _ (abs_level_mul_le (hM S)))

theorem measurable_adapted_look (hH : Continuous H) (hF : Continuous F) (h : Levels R) :
    Measurable fun σ => look hab H F (R σ) σ := by
  simp only [level_sum fun S => look hab H F S]
  exact Finset.measurable_sum _ fun S _ =>
    (measurable_level h S).mul (continuous_look hab hH hF).measurable

/-- The tower property for a read set which is known from what has been read. -/
theorem mean_adapted_look (hH : Continuous H) (hF : Continuous F) (hR : Adapted a b R)
    (h : Levels R)
    (hG : ∀ σ τ : I → Spin N, (∀ i ∈ R σ, spinProj a b (σ i) = spinProj a b (τ i)) → G τ = G σ)
    (hm : Measurable G) {M : ℝ} (hM : ∀ σ, |G σ| ≤ M) :
    mean H (fun σ => G σ * look hab H F (R σ) σ) = mean H (fun σ => G σ * F σ) := by
  obtain ⟨M', h'⟩ := exists_bound hF
  have hb {K : (I → Spin N) → ℝ} (hK : ∀ σ, |K σ| ≤ M') (σ : I → Spin N) :
      |G σ * K σ| ≤ M * M' := by
    rw [abs_mul]
    exact mul_le_mul (hM σ) (hK σ) (abs_nonneg _) ((abs_nonneg _).trans (hM σ))
  rw [mean_level_sum (Φ := fun S σ => G σ * look hab H F S σ) hH h
      (fun S => hm.mul (continuous_look hab hH hF).measurable)
      (fun S => hb (abs_look_le hab hH hF h')),
    mean_level_sum (R := R) (Φ := fun _ σ => G σ * F σ) hH h (fun _ => hm.mul hF.measurable)
      (fun _ => hb h')]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [← mul_assoc]
  exact mean_known_look hab hH hF (known_level_mul hR S hG) ((measurable_level h S).mul hm)
    (abs_level_mul_le hM)

theorem mean_adapted (hH : Continuous H) (hF : Continuous F) (hR : Adapted a b R)
    (h : Levels R) : mean H (fun σ => look hab H F (R σ) σ) = mean H F := by
  simpa only [one_mul] using mean_adapted_look (G := fun _ => 1) (M := 1) hab hH hF hR h
    (fun _ _ _ => rfl) measurable_const (fun _ => by simp)

variable {φ : ℝ → ℝ}

/-- A convex reading of the prediction increases when more sites are read. -/
theorem mean_adapted_convex_mono (hH : Continuous H) (hF : Continuous F)
    (hc : ConvexOn ℝ Set.univ φ) (hφ : Continuous φ) (hR : Adapted a b R) (h : Levels R)
    (hs : ∀ σ, R σ ⊆ S') :
    mean H (fun σ => φ (look hab H F (R σ) σ)) ≤ mean H (fun σ => φ (look hab H F S' σ)) := by
  have hl (S : Finset I) := hφ.comp (continuous_look (S := S) hab hH hF)
  choose M hM using fun S => exists_bound (hl S)
  rw [mean_level_sum (Φ := fun S σ => φ (look hab H F S σ)) hH h (fun S => (hl S).measurable) hM,
    mean_level_sum (R := R) (Φ := fun _ σ => φ (look hab H F S' σ)) hH h
      (fun _ => (hl S').measurable) (fun _ => hM S')]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S ⊆ S'
  · exact mean_convex_look_mono hab hH hF hc hφ (known_level hR S) (measurable_level h S)
      level_nonneg abs_level_le hS
  · have h0 (σ : I → Spin N) : level R S σ = 0 := ite_eq_right fun he : R σ = S => hS (he ▸ hs σ)
    simp only [h0, zero_mul, le_refl]

/-- A convex reading of the prediction is at most the convex reading of the observable. -/
theorem mean_adapted_convex_le (hH : Continuous H) (hF : Continuous F)
    (hc : ConvexOn ℝ Set.univ φ) (hφ : Continuous φ) (hR : Adapted a b R) (h : Levels R) :
    mean H (fun σ => φ (look hab H F (R σ) σ)) ≤ mean H (fun σ => φ (F σ)) := by
  refine (mean_adapted_convex_mono hab hH hF hc hφ hR h fun σ => Finset.subset_univ (R σ)).trans ?_
  simpa only [one_mul] using mean_convex_look_le (S := Finset.univ) (G := fun _ => 1) (M := 1)
    hab hH hF hc hφ (fun _ _ _ => rfl) measurable_const (fun _ => zero_le_one) (fun _ => by simp)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
