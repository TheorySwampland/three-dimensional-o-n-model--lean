module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ReflectedMoment
import MaximalCorrelation.Covariance

/-! Symmetry and Cauchy–Schwarz for the reflected field pairing.
An insertion of zero reflected norm annihilates every monomial on the
other side, including the empty monomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (ReflectionPositive sq_le_of_quadratic)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}
  {I J : Type*} [Fintype I] [Fintype J] {v : SpinSpace N} {R : ℕ → Scale} {s : ℕ → ℝ}
  {H : Set Site} {θ : Site → Site} {Θ : Point 2 → Point 2}

theorem fieldPolynomial_reflect (v : SpinSpace N) (r : Scale) (hΘ : Function.Involutive Θ)
    (hs : ∀ x, samplePoint r (θ x) = Θ (samplePoint r x))
    (c : I → ℝ) {n : I → ℕ} (f f' : ∀ i, Fin (n i) → SpinTest N)
    (hf' : ∀ i j y, f' i j y = f i j (Θ y)) (σ : SpinConfiguration N) :
    fieldPolynomial c f (fluctuation v r (σ ∘ θ)) = fieldPolynomial c f' (fluctuation v r σ) := by
  refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (Finset.prod_congr rfl fun j _ => ?_)
  exact fluctuation_reflect v r hΘ hs _ _ (hf' i j) σ

theorem integral_reflectedPolynomial_symm_at_scale
    (hm : MeasurePreserving (fun σ => σ ∘ θ) ν.toMeasure ν.toMeasure)
    (v : SpinSpace N) (r : Scale)
    (hΘ : Function.Involutive Θ) (hs : ∀ x, samplePoint r (θ x) = Θ (samplePoint r x))
    (c : I → ℝ) {n : I → ℕ} (f f' : ∀ i, Fin (n i) → SpinTest N)
    (d : J → ℝ) {m : J → ℕ} (g g' : ∀ i, Fin (m i) → SpinTest N)
    (hf' : ∀ i j y, f' i j y = f i j (Θ y)) (hg' : ∀ i j y, g' i j y = g i j (Θ y)) :
    (∫ ω, fieldPolynomial c f ω * fieldPolynomial d g' ω
        ∂(ν.map (fluctuation v r)).toMeasure) =
      ∫ ω, fieldPolynomial c f' ω * fieldPolynomial d g ω
        ∂(ν.map (fluctuation v r)).toMeasure := by
  have hfg : Continuous fun ω => fieldPolynomial c f ω * fieldPolynomial d g' ω :=
    (continuous_fieldPolynomial c f).mul (continuous_fieldPolynomial d g')
  have hfg' : Continuous fun ω => fieldPolynomial c f' ω * fieldPolynomial d g ω :=
    (continuous_fieldPolynomial c f').mul (continuous_fieldPolynomial d g)
  have hr := (continuous_fluctuation v r).measurable.aemeasurable (μ := ν.toMeasure)
  rw [ProbabilityMeasure.toMeasure_map,integral_map hr hfg.aestronglyMeasurable,
    integral_map hr hfg'.aestronglyMeasurable]
  have he := integral_map hm.aemeasurable
    (hfg.comp (continuous_fluctuation v r)).aestronglyMeasurable
  rw [hm.map_eq] at he
  have hg (i j y) : g i j y = g' i j (Θ y) := by rw [hg',hΘ]
  refine he.trans (integral_congr_ae (.of_forall fun σ => ?_))
  exact congrArg₂ (· * ·) (fieldPolynomial_reflect v _ hΘ hs c f f' hf' σ)
    (fieldPolynomial_reflect v _ hΘ hs d g' g hg σ)

/-- Symmetry of the reflected pairing for a limit in arbitrary normalizations. -/
theorem integral_reflectedPolynomial_symm_scaled
    (hm : MeasurePreserving (fun σ => σ ∘ θ) ν.toMeasure ν.toMeasure)
    (hΘ : Function.Involutive Θ) (hs : ∀ (r : Scale) x, samplePoint r (θ x) = Θ (samplePoint r x))
    (hl : HasFieldLimit atTop (fun k => ν.map (fun σ => s k • fluctuation v (R k) σ)) μ)
    (c : I → ℝ) {n : I → ℕ} (f f' : ∀ i, Fin (n i) → SpinTest N)
    (d : J → ℝ) {m : J → ℕ} (g g' : ∀ i, Fin (m i) → SpinTest N)
    (hf' : ∀ i j y, f' i j y = f i j (Θ y)) (hg' : ∀ i j y, g' i j y = g i j (Θ y)) :
    (∫ ω, fieldPolynomial c f ω * fieldPolynomial d g' ω ∂μ.toMeasure) =
      ∫ ω, fieldPolynomial c f' ω * fieldPolynomial d g ω ∂μ.toMeasure := by
  have hfg : Continuous fun ω => fieldPolynomial c f ω * fieldPolynomial d g' ω :=
    (continuous_fieldPolynomial c f).mul (continuous_fieldPolynomial d g')
  have hfg' : Continuous fun ω => fieldPolynomial c f' ω * fieldPolynomial d g ω :=
    (continuous_fieldPolynomial c f').mul (continuous_fieldPolynomial d g)
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_integral_fieldPolynomial_mul hl c f d g')
    (tendsto_integral_fieldPolynomial_mul hl c f' d g) (.of_forall fun k => ?_)
  dsimp only
  rw [integral_smul_fluctuation ν (s k) v (R k) hfg,
    integral_smul_fluctuation ν (s k) v (R k) hfg']
  simp only [fieldPolynomial_smul]
  exact integral_reflectedPolynomial_symm_at_scale hm v (R k) hΘ (hs _) _ f f' _ g g' hf' hg'

/-- The reflection can be moved between the two factors without a support condition. -/
theorem integral_reflectedPolynomial_symm
    (hm : MeasurePreserving (fun σ => σ ∘ θ) ν.toMeasure ν.toMeasure)
    (hΘ : Function.Involutive Θ) (hs : ∀ (r : Scale) x, samplePoint r (θ x) = Θ (samplePoint r x))
    (hl : HasFieldLimit atTop (fun k => ν.map (fluctuation v (R k))) μ)
    (c : I → ℝ) {n : I → ℕ} (f f' : ∀ i, Fin (n i) → SpinTest N)
    (d : J → ℝ) {m : J → ℕ} (g g' : ∀ i, Fin (m i) → SpinTest N)
    (hf' : ∀ i j y, f' i j y = f i j (Θ y)) (hg' : ∀ i j y, g' i j y = g i j (Θ y)) :
    (∫ ω, fieldPolynomial c f ω * fieldPolynomial d g' ω ∂μ.toMeasure) =
      ∫ ω, fieldPolynomial c f' ω * fieldPolynomial d g ω ∂μ.toMeasure :=
  integral_reflectedPolynomial_symm_scaled hm hΘ hs (fieldLimit_one_smul hl) c f f' d g g' hf' hg'

/-- Pair two finite lists of monomials with independent degrees. -/
def sumTests {n : I → ℕ} {m : J → ℕ} (f : ∀ i, Fin (n i) → SpinTest N)
    (g : ∀ j, Fin (m j) → SpinTest N) : ∀ a : I ⊕ J, Fin (Sum.elim n m a) → SpinTest N
  | .inl i => f i
  | .inr j => g j

theorem fieldPolynomial_sumTests (t : ℝ) (c : I → ℝ) {n : I → ℕ}
    (f : ∀ i, Fin (n i) → SpinTest N) (d : J → ℝ) {m : J → ℕ}
    (g : ∀ j, Fin (m j) → SpinTest N) (ω : Field N) :
    fieldPolynomial (Sum.elim (fun i => t * c i) d) (sumTests f g) ω =
      t * fieldPolynomial c f ω + fieldPolynomial d g ω := by
  simp only [fieldPolynomial,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sumTests,
    Finset.mul_sum,mul_assoc]
  rfl

private theorem reflected_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {F F' G G' : Ω → ℝ}
    (ha : Integrable (fun ω => F ω * F' ω) ρ)
    (hb : Integrable (fun ω => F ω * G' ω) ρ)
    (hb' : Integrable (fun ω => F' ω * G ω) ρ)
    (hc : Integrable (fun ω => G ω * G' ω) ρ)
    (hs : (∫ ω, F ω * G' ω ∂ρ) = ∫ ω, F' ω * G ω ∂ρ)
    (hp : ∀ t : ℝ, 0 ≤ ∫ ω, (t * F ω + G ω) * (t * F' ω + G' ω) ∂ρ) :
    (∫ ω, F' ω * G ω ∂ρ) ^ 2 ≤ (∫ ω, F ω * F' ω ∂ρ) * (∫ ω, G ω * G' ω ∂ρ) := by
  apply sq_le_of_quadratic
  intro t
  have he (ω : Ω) : (t * F ω + G ω) * (t * F' ω + G' ω) =
      (t * t) * (F ω * F' ω) + t * (F ω * G' ω) + t * (F' ω * G ω) + G ω * G' ω := by ring
  have h := hp t
  have hab := (ha.const_mul (t * t)).add (hb.const_mul t)
  simp only [he] at h
  rw [integral_add (by exact hab.add (hb'.const_mul t)) hc,
    integral_add (by exact hab) (hb'.const_mul t),
    integral_add (ha.const_mul (t * t)) (hb.const_mul t),integral_const_mul,
    integral_const_mul,integral_const_mul,hs] at h
  linarith only [h]

/-- Cauchy–Schwarz for the raw reflected moments of two finite polynomials,
with arbitrary normalizations of the field. -/
theorem integral_reflectedPolynomial_sq_le_scaled
    (hr : ReflectionPositive ν.toMeasure H θ)
    (hm : MeasurePreserving (fun σ => σ ∘ θ) ν.toMeasure ν.toMeasure)
    (hΘ : Function.Involutive Θ) (hs : ∀ (r : Scale) x, samplePoint r (θ x) = Θ (samplePoint r x))
    (hl : HasFieldLimit atTop (fun k => ν.map (fun σ => s k • fluctuation v (R k) σ)) μ)
    (c : I → ℝ) {n : I → ℕ} (f f' : ∀ i, Fin (n i) → SpinTest N)
    (d : J → ℝ) {m : J → ℕ} (g g' : ∀ i, Fin (m i) → SpinTest N)
    (hf : ∀ i j, HasCompactSupport (⇑(f i j))) (hg : ∀ i j, HasCompactSupport (⇑(g i j)))
    (hF : ∀ᶠ k in atTop, ∀ i j x, x ∉ H → f i j (samplePoint (R k) x) = 0)
    (hG : ∀ᶠ k in atTop, ∀ i j x, x ∉ H → g i j (samplePoint (R k) x) = 0)
    (hf' : ∀ i j y, f' i j y = f i j (Θ y)) (hg' : ∀ i j y, g' i j y = g i j (Θ y)) :
    (∫ ω, fieldPolynomial c f' ω * fieldPolynomial d g ω ∂μ.toMeasure) ^ 2 ≤
      (∫ ω, fieldPolynomial c f ω * fieldPolynomial c f' ω ∂μ.toMeasure) *
      (∫ ω, fieldPolynomial d g ω * fieldPolynomial d g' ω ∂μ.toMeasure) := by
  have hi := fun k u => (hl.2 k u).1
  refine reflected_integral_sq_le (integrable_fieldPolynomial_mul hi c f c f')
    (integrable_fieldPolynomial_mul hi c f d g') (integrable_fieldPolynomial_mul hi c f' d g)
    (integrable_fieldPolynomial_mul hi d g d g')
    (integral_reflectedPolynomial_symm_scaled hm hΘ hs hl c f f' d g g' hf' hg') ?_
  intro t
  have hmom := integral_reflectedPolynomial_nonneg_scaled hr hΘ hs hl
    (Sum.elim (fun i => t * c i) d) (sumTests f g) (sumTests f' g')
  have hcompact : ∀ i j, HasCompactSupport (⇑(sumTests f g i j)) := by
    rintro (i|i)
    · exact hf i
    · exact hg i
  have hh : ∀ᶠ k in atTop, ∀ i j x, x ∉ H → sumTests f g i j (samplePoint (R k) x) = 0 := by
    filter_upwards [hF,hG] with k hk hk'
    rintro (i|i)
    · exact hk i
    · exact hk' i
  have hmirror : ∀ i j y, sumTests f' g' i j y = sumTests f g i j (Θ y) := by
    rintro (i|i)
    · exact hf' i
    · exact hg' i
  simpa only [fieldPolynomial_sumTests] using hmom hcompact hh hmirror

/-- Cauchy–Schwarz for the raw reflected moments of two finite polynomials. -/
theorem integral_reflectedPolynomial_sq_le
    (hr : ReflectionPositive ν.toMeasure H θ)
    (hm : MeasurePreserving (fun σ => σ ∘ θ) ν.toMeasure ν.toMeasure)
    (hΘ : Function.Involutive Θ) (hs : ∀ (r : Scale) x, samplePoint r (θ x) = Θ (samplePoint r x))
    (hl : HasFieldLimit atTop (fun k => ν.map (fluctuation v (R k))) μ)
    (c : I → ℝ) {n : I → ℕ} (f f' : ∀ i, Fin (n i) → SpinTest N)
    (d : J → ℝ) {m : J → ℕ} (g g' : ∀ i, Fin (m i) → SpinTest N)
    (hf : ∀ i j, HasCompactSupport (⇑(f i j))) (hg : ∀ i j, HasCompactSupport (⇑(g i j)))
    (hF : ∀ᶠ k in atTop, ∀ i j x, x ∉ H → f i j (samplePoint (R k) x) = 0)
    (hG : ∀ᶠ k in atTop, ∀ i j x, x ∉ H → g i j (samplePoint (R k) x) = 0)
    (hf' : ∀ i j y, f' i j y = f i j (Θ y)) (hg' : ∀ i j y, g' i j y = g i j (Θ y)) :
    (∫ ω, fieldPolynomial c f' ω * fieldPolynomial d g ω ∂μ.toMeasure) ^ 2 ≤
      (∫ ω, fieldPolynomial c f ω * fieldPolynomial c f' ω ∂μ.toMeasure) *
      (∫ ω, fieldPolynomial d g ω * fieldPolynomial d g' ω ∂μ.toMeasure) :=
  integral_reflectedPolynomial_sq_le_scaled hr hm hΘ hs (fieldLimit_one_smul hl)
    c f f' d g g' hf hg hF hG hf' hg'

/-- A single reflected insertion with vanishing reflected square pairs to
zero with a product of any number of tests on the original side. -/
theorem integral_reflected_mul_prod_eq_zero_scaled {n : ℕ}
    (hr : ReflectionPositive ν.toMeasure H θ)
    (hm : MeasurePreserving (fun σ => σ ∘ θ) ν.toMeasure ν.toMeasure)
    (hΘ : Function.Involutive Θ) (hs : ∀ (r : Scale) x, samplePoint r (θ x) = Θ (samplePoint r x))
    (hl : HasFieldLimit atTop (fun k => ν.map (fun σ => s k • fluctuation v (R k) σ)) μ)
    (f f' : SpinTest N) (g g' : Fin n → SpinTest N)
    (hf : HasCompactSupport (⇑f)) (hg : ∀ j, HasCompactSupport (⇑(g j)))
    (hF : ∀ᶠ k in atTop, ∀ x, x ∉ H → f (samplePoint (R k) x) = 0)
    (hG : ∀ᶠ k in atTop, ∀ j x, x ∉ H → g j (samplePoint (R k) x) = 0)
    (hf' : ∀ y, f' y = f (Θ y)) (hg' : ∀ j y, g' j y = g j (Θ y))
    (h0 : (∫ ω, ω f * ω f' ∂μ.toMeasure) = 0) :
    (∫ ω, ω f' * (∏ j, ω (g j)) ∂μ.toMeasure) = 0 := by
  have h := integral_reflectedPolynomial_sq_le_scaled hr hm hΘ hs hl
    (fun _ : Fin 1 => 1) (n := fun _ => 1) (fun _ _ => f) (fun _ _ => f')
    (fun _ : Fin 1 => 1) (m := fun _ => n) (fun _ => g) (fun _ => g')
    (fun _ _ => hf) (fun _ => hg) (hF.mono fun _ hk _ _ => hk)
    (hG.mono fun _ hk _ => hk) (fun _ _ => hf') (fun _ => hg')
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  simpa only [fieldPolynomial,Fin.sum_univ_one,one_mul,Fin.prod_univ_one,h0,zero_mul] using h

theorem integral_reflected_mul_prod_eq_zero {n : ℕ}
    (hr : ReflectionPositive ν.toMeasure H θ)
    (hm : MeasurePreserving (fun σ => σ ∘ θ) ν.toMeasure ν.toMeasure)
    (hΘ : Function.Involutive Θ) (hs : ∀ (r : Scale) x, samplePoint r (θ x) = Θ (samplePoint r x))
    (hl : HasFieldLimit atTop (fun k => ν.map (fluctuation v (R k))) μ)
    (f f' : SpinTest N) (g g' : Fin n → SpinTest N)
    (hf : HasCompactSupport (⇑f)) (hg : ∀ j, HasCompactSupport (⇑(g j)))
    (hF : ∀ᶠ k in atTop, ∀ x, x ∉ H → f (samplePoint (R k) x) = 0)
    (hG : ∀ᶠ k in atTop, ∀ j x, x ∉ H → g j (samplePoint (R k) x) = 0)
    (hf' : ∀ y, f' y = f (Θ y)) (hg' : ∀ j y, g' j y = g j (Θ y))
    (h0 : (∫ ω, ω f * ω f' ∂μ.toMeasure) = 0) :
    (∫ ω, ω f' * (∏ j, ω (g j)) ∂μ.toMeasure) = 0 :=
  integral_reflected_mul_prod_eq_zero_scaled hr hm hΘ hs (fieldLimit_one_smul hl)
    f f' g g' hf hg hF hG hf' hg' h0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
