module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines

/-!
# Derivatives of the magnetic kernel at a given spacing

All derivatives of a magnetic word are bounded by a fixed power of the
inverse spacing. The bound does not use the size of the configuration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function
open scoped ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {ι : Type} [Fintype ι] {δ : ℝ}

theorem word_analytic (h : IsConformalScalingLimit ν S z μ M W K Δ) (l : ι → Fin 2)
    {y : ι → Point 2} (hy : Injective y) : AnalyticAt ℝ (word K l) y := by
  let R : (ι → Point 2) →L[ℝ] Config 2 (Fintype.card ι) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ((Fintype.equivFin ι).symm i)
  exact (h.analytic _ (l ∘ (Fintype.equivFin ι).symm) _
    (hy.comp (Equiv.injective _))).comp (f := R) (R.analyticAt y)

omit [Fintype ι] in
theorem Apart.move [DecidableEq ι] {y : ι → Point 2} (hy : Apart δ y) (hδ : 0 < δ) (i : ι)
    {e : Point 2} (he : radius e = 1) {t : ℝ} (ht : |t| < δ/16) :
    Injective (update y i (y i + t • e)) := by
  refine (hy.near (s := δ/4) fun j => ?_).injective (by linarith)
  by_cases hj : j = i
  · subst j
    rw [update_self, add_sub_cancel_left, radius_line t he]
    linarith
  · rw [update_of_ne hj, sub_self]
    simp only [radius, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, Real.sqrt_zero]
    positivity

/-- Any point of the word moves along any unit direction. -/
theorem word_section [DecidableEq ι] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (l : ι → Fin 2) (y : ι → Point 2),
      Apart δ y → ∀ (i : ι) (e : Point 2), radius e = 1 →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 (δ/16)) ∧
        (∀ w ∈ ball 0 (δ/16), ‖F w‖ ≤ C * (δ⁻¹) ^ (2 * Fintype.card ι + 1)) ∧
        ∀ t : ℝ, |t| < δ/16 → F t = (word K l (update y i (y i + t • e)) : ℂ) := by
  choose C hC hp using fun i : ι => point_section hν hS h {j // ¬ j = i}
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, ?_⟩
  intro δ hδ h₁ l y hy i e he
  obtain ⟨F, hF, hb, ht⟩ := hp i δ hδ h₁ (l i) (fun j => l j) (fun j => y j) (y i) e he
    (fun j k hjk => hy _ _ fun h => hjk (Subtype.ext h)) (fun j => hy _ _ j.2)
  refine ⟨F, hF, fun w hw => (hb w hw).trans ?_, fun t ht' => (ht t ht').trans ?_⟩
  · refine mul_le_mul (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
      (pow_le_pow_right₀ ((one_le_inv₀ hδ).mpr h₁) ?_) (by positivity)
      (Finset.sum_nonneg fun j _ => hC j)
    have := Fintype.card_subtype_le fun j => ¬ j = i
    omega
  · let g : Fin 1 ⊕ {j // ¬ j = i} ≃ ι :=
      (Equiv.sumCongr (Equiv.ofUnique (Fin 1) {j // j = i}) (Equiv.refl _)).trans
        (Equiv.sumCompl fun j => j = i)
    have hg (j : Fin 1) : g (Sum.inl j) = i := (Equiv.ofUnique (Fin 1) {j // j = i} j).2
    have hw := word_congr (permutes_of_conformal (magneticExtension_conformal hν hS h))
      (l := l) (hy.move hδ i he ht') g
    refine congrArg Complex.ofReal (Eq.trans ?_ hw)
    congr 1
    · funext j
      rcases j with j | j <;> simp [g]
    · funext j
      rcases j with j | j
      · rw [comp_apply, hg, update_self, Sum.elim_inl]
      · simp [g, j.2]

/-- Every derivative costs a fixed power of the inverse spacing. -/
theorem word_derivative (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ι : Type) [Fintype ι] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (l : ι → Fin 2) (y : ι → Point 2),
      Apart δ y → ‖iteratedFDeriv ℝ n (word K l) y‖ ≤ C * (δ⁻¹) ^ d := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he =>
    refine ⟨‖iteratedFDeriv ℝ n (word K fun _ : ι => 0) 0‖, norm_nonneg _, 0, ?_⟩
    intro δ _ _ l y _
    rw [Subsingleton.elim l fun _ => 0, Subsingleton.elim y 0, pow_zero, mul_one]
  | inr he =>
    obtain ⟨C₁, hC₁, hc⟩ := line_derivative ι n
    obtain ⟨C₂, hC₂, hs⟩ := word_section (ι := ι) hν hS h
    let D := 2 * Fintype.card ι + 1
    refine ⟨C₁ * (C₂ * 2 ^ D + 1) * 32 ^ n, by positivity, D + n, ?_⟩
    intro δ hδ h₁ l y hy
    have hδ' := (one_le_inv₀ hδ).mpr h₁
    have hb := hc (word K l) y (δ/2/16) (C₂ * ((δ/2)⁻¹) ^ D + 1) (by positivity) (by positivity)
      fun v hv => by
        have ha : Apart (δ/2) v := (hy.near hv).mono (by linarith)
        refine ⟨(word_analytic h l (ha.injective (half_pos hδ))).contDiffAt, fun i d => ?_⟩
        obtain ⟨F, hF, hb, ht⟩ := hs (δ/2) (half_pos hδ) (by linarith) l v ha i _ (radius_axis d)
        exact ⟨F, hF, fun w hw => (hb w hw).trans (le_add_of_nonneg_right zero_le_one), ht⟩
    have h₂ : ((δ/2)⁻¹) ^ D = 2 ^ D * (δ⁻¹) ^ D := by rw [inv_div, div_eq_mul_inv, mul_pow]
    have h₃ : ((δ/2/16)⁻¹) ^ n = 32 ^ n * (δ⁻¹) ^ n := by
      rw [show (δ/2/16)⁻¹ = 32 * δ⁻¹ by rw [div_div, inv_div, div_eq_mul_inv]; norm_num, mul_pow]
    have hB : C₂ * ((δ/2)⁻¹) ^ D + 1 ≤ (C₂ * 2 ^ D + 1) * (δ⁻¹) ^ D := by
      rw [h₂]
      linarith [one_le_pow₀ (n := D) hδ']
    refine hb.trans ?_
    calc
      _ ≤ C₁ * ((C₂ * 2 ^ D + 1) * (δ⁻¹) ^ D) * ((δ/2/16)⁻¹) ^ n := by gcongr
      _ = _ := by rw [h₃, pow_add]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
