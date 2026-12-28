module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Cauchy

/-!
# A bounded local observable and its mean over a magnetic record

The mean over the cells of a finite magnetic record keeps the sup bound
and does not increase the second moment. The remainder is small in the
reflection norm of one plane, uniformly in the observable.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory Recovery
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Sphere (Below mirrorSquare)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {b : ℕ → Cut} {j : ℕ} {D : ℝ} {a : Spacing}

/-- The first bits of the magnetic record of a field. -/
abbrev marks (b : ℕ → Cut) (j : ℕ) : Field 2 → Fin j → Bool :=
  record (fun i ω => ω (b i.val).test) fun i => (b i.val).level

/-- The lattice field in magnetic units. -/
abbrev sampled (z : Spacing → Spacing) (S : LatticeFamily) (a : Spacing)
    (σ : SpinConfiguration 2) : Field 2 := (z a).val • S a σ

theorem sampled_measurable (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing) :
    Measurable (sampled z S a) :=
  (continuous_const_smul (z a).val).measurable.comp (hS a).1

theorem marks_measurable (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing) (j : ℕ) :
    Measurable fun σ => marks b j (sampled z S a σ) := by
  refine Measurable.of_eval fun i => ?_
  have hm : Measurable fun σ => sampled z S a σ (b i.val).test :=
    (continuous_eval_const (b i.val).test).measurable.comp (sampled_measurable hS z a)
  have hs := measurableSet_lt hm (measurable_const (a := (b i.val).level))
  refine measurable_to_bool ?_
  convert hs using 1
  ext σ
  simp [record]

theorem sampled_local (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    {f : SpinTest 2} (hf : Recovery.Inside f) :
    DependsOn (fun σ => sampled z S a σ f) (location a ⁻¹' cube) := by
  intro σ τ h
  have he : S a σ f = S a τ f := by
    refine ((hS a).2 σ f).unique (((hS a).2 τ f).congr_fun fun x => ?_)
    by_cases hx : f (fun i => a.val * (x i : ℝ)) = 0
    · rw [hx, inner_zero_left, inner_zero_left]
    · have hm : x ∈ location a ⁻¹' cube := hf.2 (subset_tsupport _ hx)
      rw [h _ hm]
  change (z a).val • S a σ f = (z a).val • S a τ f
  rw [he]

theorem marks_local (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (hb : ∀ i, Recovery.Inside (b i).test) (j : ℕ) :
    DependsOn (fun σ => marks b j (sampled z S a σ)) (location a ⁻¹' cube) := by
  intro σ τ h
  funext i
  have he := sampled_local hS z a (hb i.val) h
  simp only at he
  simp only [record, he]

def cellMean (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : SpinConfiguration 2 → Fin j → Bool)
    (X : Observable) (s : Fin j → Bool) : ℝ :=
  (∫ τ in {τ | R τ = s}, X τ ∂ν.toMeasure) / ν.toMeasure.real {τ | R τ = s}

private theorem cellMean_mul (R : SpinConfiguration 2 → Fin j → Bool) (X : Observable)
    (s : Fin j → Bool) :
    cellMean ν R X s * ν.toMeasure.real {τ | R τ = s} = ∫ τ in {τ | R τ = s}, X τ ∂ν.toMeasure := by
  by_cases h : ν.toMeasure.real {τ | R τ = s} = 0
  · rw [h, mul_zero]
    have h₀ : ν.toMeasure {τ | R τ = s} = 0 := (measureReal_eq_zero_iff).mp h
    rw [Measure.restrict_eq_zero.mpr h₀, integral_zero_measure]
  · exact div_mul_cancel₀ _ h

theorem cellMean_unit {R : SpinConfiguration 2 → Fin j → Bool} {X : Observable}
    (hX : Measurable X) (h : ∀ σ, X σ ∈ Set.Icc (0 : ℝ) 1) (s : Fin j → Bool) :
    0 ≤ cellMean ν R X s ∧ cellMean ν R X s ≤ 1 := by
  refine ⟨div_nonneg (integral_nonneg fun σ => (h σ).1) measureReal_nonneg, ?_⟩
  refine div_le_one_of_le₀ ?_ measureReal_nonneg
  have hi : Integrable X ν.toMeasure := Integrable.of_bound hX.aestronglyMeasurable 1
    (.of_forall fun σ => by rw [Real.norm_of_nonneg (h σ).1]; exact (h σ).2)
  refine (integral_mono hi.integrableOn (integrable_const (1 : ℝ)) fun σ => (h σ).2).trans_eq ?_
  simp [Measure.real]

/-- The remainder is orthogonal to every function of the record. -/
theorem orthogonal {R : SpinConfiguration 2 → Fin j → Bool} (hR : Measurable R)
    {X : Observable} (hX : Integrable X ν.toMeasure) (g : (Fin j → Bool) → ℝ) :
    ∫ σ, g (R σ) * (X σ - cellMean ν R X (R σ)) ∂ν.toMeasure = 0 := by
  classical
  have hm (s : Fin j → Bool) : MeasurableSet {τ | R τ = s} := hR (measurableSet_singleton s)
  have he (σ : SpinConfiguration 2) : g (R σ) * (X σ - cellMean ν R X (R σ)) =
      ∑ s, {τ | R τ = s}.indicator (fun σ => g s * (X σ - cellMean ν R X s)) σ := by
    rw [Finset.sum_eq_single (R σ)]
    · rw [Set.indicator_of_mem (show σ ∈ {τ | R τ = R σ} from rfl)]
    · intro s _ hs
      exact Set.indicator_of_notMem (show σ ∉ {τ | R τ = s} from fun h => hs (Eq.symm h)) _
    · simp
  have hi (s : Fin j → Bool) : Integrable (fun σ => g s * (X σ - cellMean ν R X s)) ν.toMeasure :=
    (hX.sub (integrable_const _)).const_mul _
  simp only [he]
  rw [integral_finsetSum _ fun s _ => (hi s).indicator (hm s)]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [integral_indicator (hm s), integral_const_mul,
    integral_sub hX.integrableOn (integrable_const _), integral_const, smul_eq_mul,
    ← cellMean_mul]
  simp [Measure.real, mul_comm]

theorem residual_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (a : Spacing) (b : ℕ → Cut) (j : ℕ) (X : Observable)
    (σ : SpinConfiguration 2) :
    Recovery.residual ν b j (sampled z S a) X σ =
      X σ - cellMean ν (fun τ => marks b j (sampled z S a τ)) X (marks b j (sampled z S a σ)) := by
  have he : {τ | ∀ i : Fin j, bits b (sampled z S a τ) i.val = bits b (sampled z S a σ) i.val} =
      {τ | marks b j (sampled z S a τ) = marks b j (sampled z S a σ)} := by
    ext τ
    exact funext_iff.symm
  simp only [Recovery.residual, cellMean, he]

/-- One finite record serves all local observables with a given bound. -/
theorem exists_mean (hS : IsRawField S) (hc : CubeRecovery ν S z μ) :
    ∃ b : ℕ → Cut, Generates μ b ∧ ∀ D : ℝ, 0 < D → ∀ ε : ℝ, 0 < ε →
      ∃ j : ℕ, ∀ᶠ a : Spacing in atBot, ∀ Z : Observable, Measurable Z →
        DependsOn Z (location a ⁻¹' cube) → (∀ σ, |Z σ| ≤ D) →
        ∃ g : (Fin j → Bool) → ℝ, (∀ s, |g s| ≤ D) ∧
          (∫ σ, g (marks b j (sampled z S a σ)) ^ 2 ∂ν.toMeasure) ≤ ∫ σ, Z σ ^ 2 ∂ν.toMeasure ∧
          |mirrorSquare ν 0 (fun σ => Z σ - g (marks b j (sampled z S a σ)))| ≤ ε := by
  obtain ⟨b, hb, h⟩ := hc
  refine ⟨b, hb, fun D hD ε hε => ?_⟩
  have hD₀ := hD.ne'
  obtain ⟨j, hj⟩ := (h (ε / (4 * D ^ 2)) (by positivity)).exists
  refine ⟨j, hj.mono fun a ha Z hZ hz hbound => ?_⟩
  let X : Observable := fun σ => (Z σ / D + 1) / 2
  let R := fun σ => marks b j (sampled z S a σ)
  have hR : Measurable R := marks_measurable hS z a j
  have hX : Measurable X := ((hZ.div_const D).add_const 1).div_const 2
  have hX' (σ : SpinConfiguration 2) : X σ ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hbound σ)
    have h₃ : -1 ≤ Z σ / D := (le_div_iff₀ hD).mpr (by linarith)
    have h₄ : Z σ / D ≤ 1 := (div_le_one hD).mpr h₂
    exact ⟨by unfold X; linarith, by unfold X; linarith⟩
  let m := cellMean ν R X
  have hm := cellMean_unit (ν := ν) (R := R) hX hX'
  let g : (Fin j → Bool) → ℝ := fun s => D * (2 * m s - 1)
  let Y : Observable := fun σ => X σ - m (R σ)
  have hY (σ : SpinConfiguration 2) : Z σ - g (R σ) = 2 * D * Y σ := by
    unfold Y X g
    field_simp
    ring
  have hi {F : Observable} (hF : Measurable F) {C : ℝ} (hC : ∀ σ, |F σ| ≤ C) :
      Integrable F ν.toMeasure := Integrable.of_bound hF.aestronglyMeasurable C (.of_forall hC)
  have hXi := hi hX (C := 1) fun σ => by rw [abs_of_nonneg (hX' σ).1]; exact (hX' σ).2
  have hg (s : Fin j → Bool) : |g s| ≤ D := by
    rw [abs_mul, abs_of_pos hD]
    refine mul_le_of_le_one_right hD.le (abs_le.mpr ⟨?_, ?_⟩) <;>
      linarith [(hm s).1, (hm s).2]
  have hgm : Measurable fun σ => g (R σ) := (measurable_of_finite g).comp hR
  have hYm : Measurable Y := hX.sub ((measurable_of_finite m).comp hR)
  have hYb (σ : SpinConfiguration 2) : |Y σ| ≤ 1 := by
    unfold Y
    exact abs_le.mpr ⟨by linarith [(hX' σ).1, (hm (R σ)).2], by linarith [(hX' σ).2, (hm (R σ)).1]⟩
  refine ⟨g, hg, ?_, ?_⟩
  · have hsum (σ : SpinConfiguration 2) : Z σ ^ 2 =
        g (R σ) ^ 2 + ((2 * D * Y σ) ^ 2 + 4 * D * (g (R σ) * Y σ)) := by
      rw [show Z σ = g (R σ) + 2 * D * Y σ by linarith [hY σ]]
      ring
    have i₁ : Integrable (fun σ => g (R σ) ^ 2) ν.toMeasure := hi (hgm.pow_const 2) (C := D ^ 2)
      fun σ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg _) 2
    have i₂ : Integrable (fun σ => (2 * D * Y σ) ^ 2) ν.toMeasure :=
      hi ((hYm.const_mul _).pow_const 2) (C := (2 * D) ^ 2) fun σ => by
        rw [abs_pow, abs_mul, abs_of_pos (by positivity : 0 < 2 * D)]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_right (by positivity) (hYb σ)) 2
    have i₃ : Integrable (fun σ => 4 * D * (g (R σ) * Y σ)) ν.toMeasure :=
      (hi (hgm.mul hYm) (C := D * 1) fun σ => by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hg _) (hYb σ) (abs_nonneg _) hD.le).const_mul _
    have i₄ : Integrable (fun σ => (2 * D * Y σ) ^ 2 + 4 * D * (g (R σ) * Y σ)) ν.toMeasure :=
      i₂.add i₃
    simp only [hsum]
    rw [integral_add i₁ i₄, integral_add i₂ i₃, integral_const_mul,
      orthogonal hR hXi g, mul_zero, add_zero]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  · have hx : DependsOn X (location a ⁻¹' cube) := fun _ _ he =>
      congrArg (fun u : ℝ => (u / D + 1) / 2) (hz he)
    have hb' := ha X hX hx hX'
    simp only [show ((fun σ => (z a).val • S a σ) : SpinConfiguration 2 → Field 2) = sampled z S a
      from rfl, residual_eq] at hb'
    have he : mirrorSquare ν 0 (fun σ => Z σ - g (R σ)) = 4 * D ^ 2 *
        ∫ σ, Y (σ ∘ QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0) * Y σ ∂ν.toMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      change (Z σ - g (R σ)) * (Z _ - g (R _)) = _
      rw [hY, hY]
      change _ * (_ * Y (σ ∘ QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0)) = _
      ring
    change |mirrorSquare ν 0 (fun σ => Z σ - g (R σ))| ≤ ε
    rw [he, abs_mul, abs_of_pos (by positivity)]
    have h₂ := mul_le_mul_of_nonneg_left hb'.le (by positivity : 0 ≤ 4 * D ^ 2)
    refine h₂.trans_eq ?_
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
