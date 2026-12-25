module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Fluctuation
public import MaximalCorrelation.Definition
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Reflection positivity for polynomials of the centered field. Compact
support gives a finite lattice window at each scale. All cross terms then
pass to the same field limit by convergence of mixed moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (ReflectionPositive)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}
  {I J : Type*} [Fintype I] [Fintype J]

/-- A finite real polynomial of field evaluations. Degree zero gives the constant monomial. -/
def fieldPolynomial (c : I → ℝ) {n : I → ℕ} (f : ∀ i, Fin (n i) → SpinTest N)
    (ω : Field N) : ℝ :=
  ∑ i, c i * ∏ j, ω (f i j)

theorem continuous_fieldPolynomial (c : I → ℝ) {n : I → ℕ} (f : ∀ i, Fin (n i) → SpinTest N) :
    Continuous (fieldPolynomial c f) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_product (f i))

theorem fieldPolynomial_mul (c : I → ℝ) {n : I → ℕ} (f : ∀ i, Fin (n i) → SpinTest N)
    (d : J → ℝ) {m : J → ℕ} (g : ∀ j, Fin (m j) → SpinTest N) (ω : Field N) :
    fieldPolynomial c f ω * fieldPolynomial d g ω =
      ∑ i, ∑ j, (c i * d j) * ∏ k, ω (Fin.append (f i) (g j) k) := by
  rw [fieldPolynomial,fieldPolynomial,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  exact mul_mul_mul_comm _ _ _ _

theorem integrable_fieldPolynomial_mul
    (h : ∀ (k : ℕ) (u : Fin k → SpinTest N),
      Integrable (fun ω : Field N => ∏ j, ω (u j)) μ.toMeasure)
    (c : I → ℝ) {n : I → ℕ} (f : ∀ i, Fin (n i) → SpinTest N)
    (d : J → ℝ) {m : J → ℕ} (g : ∀ j, Fin (m j) → SpinTest N) :
    Integrable (fun ω => fieldPolynomial c f ω * fieldPolynomial d g ω) μ.toMeasure := by
  simp only [fieldPolynomial_mul]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (h _ (Fin.append (f i) (g j))).const_mul _

theorem integral_fieldPolynomial_mul
    (h : ∀ (k : ℕ) (u : Fin k → SpinTest N),
      Integrable (fun ω : Field N => ∏ j, ω (u j)) μ.toMeasure)
    (c : I → ℝ) {n : I → ℕ} (f : ∀ i, Fin (n i) → SpinTest N)
    (d : J → ℝ) {m : J → ℕ} (g : ∀ j, Fin (m j) → SpinTest N) :
    (∫ ω, fieldPolynomial c f ω * fieldPolynomial d g ω ∂μ.toMeasure) =
      ∑ i, ∑ j, (c i * d j) * mixedMoment μ (Fin.append (f i) (g j)) := by
  have hi (i j) := (h _ (Fin.append (f i) (g j))).const_mul (c i * d j)
  simp only [fieldPolynomial_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul,mixedMoment]

/-- Both lists of monomials may have independent labels and degrees. -/
theorem tendsto_integral_fieldPolynomial_mul {ι : Type} {l : Filter ι} {laws : ι → FieldLaw N}
    (hl : HasFieldLimit l laws μ)
    (c : I → ℝ) {n : I → ℕ} (f : ∀ i, Fin (n i) → SpinTest N)
    (d : J → ℝ) {m : J → ℕ} (g : ∀ j, Fin (m j) → SpinTest N) :
    Tendsto (fun k => ∫ ω, fieldPolynomial c f ω * fieldPolynomial d g ω ∂(laws k).toMeasure)
      l (𝓝 (∫ ω, fieldPolynomial c f ω * fieldPolynomial d g ω ∂μ.toMeasure)) := by
  have he (k) := integral_fieldPolynomial_mul
    (μ := laws k) (fun a b => (hl.2 a b).2.1 k) c f d g
  simp only [he,integral_fieldPolynomial_mul (μ := μ) (fun a b => (hl.2 a b).1)]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (hl.2 _ (Fin.append (f i) (g j))).2.2.const_mul _

/-- A compact vector test has only finitely many nonzero samples at each scale. -/
theorem finite_sample_support (r : Scale) (f : SpinTest N) (hf : HasCompactSupport (⇑f)) :
    {x : Site | f (samplePoint r x) ≠ 0}.Finite := by
  obtain ⟨M,_,hM⟩ := hf.isBounded.exists_pos_norm_le
  refine (box ⌈M * r.val⌉₊).finite_toSet.subset ?_
  intro x hx
  have h := hM _ (subset_tsupport (⇑f) (Function.mem_support.mpr hx))
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := (norm_le_pi_norm (samplePoint r x) i).trans h
  rw [samplePoint,Real.norm_eq_abs,abs_div,abs_of_pos r.property,div_le_iff₀ r.property] at hi
  rw [Finset.mem_Icc]
  exact_mod_cast abs_le.mp (hi.trans (Nat.le_ceil _))

theorem dependsOn_fluctuation (v : SpinSpace N) (r : Scale) (f : SpinTest N) :
    DependsOn (fun σ => fluctuation v r σ f) {x : Site | f (samplePoint r x) ≠ 0} := by
  intro σ τ he
  refine ((isFluctuation v r).2 σ f).unique (((isFluctuation v r).2 τ f).congr_fun ?_)
  intro x
  by_cases hx : f (samplePoint r x) = 0
  · simp only [← show samplePoint r x = (fun i => (x i : ℝ) / r.val) from rfl,
      hx,inner_zero_left,mul_zero]
  · rw [he x hx]

variable {H : Set Site} {θ : Site → Site} {Θ : Point 2 → Point 2}

/-- The scaling identity and injectivity of sampling make the lattice map an involution. -/
theorem fluctuation_reflect (v : SpinSpace N) (r : Scale) (hΘ : Function.Involutive Θ)
    (hs : ∀ x, samplePoint r (θ x) = Θ (samplePoint r x))
    (f g : SpinTest N) (hg : ∀ y, g y = f (Θ y)) (σ : SpinConfiguration N) :
    fluctuation v r (σ ∘ θ) f = fluctuation v r σ g := by
  have ht : Function.Involutive θ := by
    intro x
    apply samplePoint_injective r
    rw [hs,hs,hΘ]
  have he := (ht.toPerm θ).hasSum_iff.mpr ((isFluctuation v r).2 σ g)
  refine ((isFluctuation v r).2 (σ ∘ θ) f).unique (he.congr_fun ?_)
  intro x
  change _ = r.val ^ (-(5 : ℝ) / 2) * ⟪g (samplePoint r (θ x)),(σ (θ x)).val - v⟫_ℝ
  rw [hg,hs,hΘ]
  rfl

theorem integral_reflectedPolynomial_nonneg_at_scale
    (hr : ReflectionPositive ν.toMeasure H θ) (v : SpinSpace N) (r : Scale)
    (hΘ : Function.Involutive Θ) (hs : ∀ x, samplePoint r (θ x) = Θ (samplePoint r x))
    (c : I → ℝ) {n : I → ℕ} (f g : ∀ i, Fin (n i) → SpinTest N)
    (hf : ∀ i j, HasCompactSupport (⇑(f i j)))
    (hH : ∀ i j x, x ∉ H → f i j (samplePoint r x) = 0)
    (hg : ∀ i j y, g i j y = f i j (Θ y)) :
    0 ≤ ∫ ω, fieldPolynomial c f ω * fieldPolynomial c g ω
      ∂(ν.map (fluctuation v r)).toMeasure := by
  let A := ⋃ i, ⋃ j, {x : Site | f i j (samplePoint r x) ≠ 0}
  have ha : A.Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun j => finite_sample_support r _ (hf i j)
  have hsA : A ⊆ H := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
    exact of_not_not fun hn => hj (hH i j x hn)
  let P := fieldPolynomial c f ∘ fluctuation v r
  have hc : Continuous P := (continuous_fieldPolynomial c f).comp (continuous_fluctuation v r)
  have hd : DependsOn P A := by
    intro σ τ he
    refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (Finset.prod_congr rfl fun j _ => ?_)
    exact dependsOn_fluctuation v r (f i j) fun x hx =>
      he x (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,hx⟩⟩)
  have hp := hr A ha hsA P
    ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),hd⟩
  have hfg : Continuous fun ω => fieldPolynomial c f ω * fieldPolynomial c g ω :=
    (continuous_fieldPolynomial c f).mul (continuous_fieldPolynomial c g)
  rw [ProbabilityMeasure.toMeasure_map,integral_map
    (continuous_fluctuation v r).measurable.aemeasurable hfg.aestronglyMeasurable]
  refine hp.trans_eq (integral_congr_ae (.of_forall fun σ => congrArg (P σ * ·) ?_))
  refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (Finset.prod_congr rfl fun j _ => ?_)
  exact fluctuation_reflect v r hΘ hs _ _ (hg i j) σ

/-- A factor on the field only changes the coefficients of a polynomial. -/
theorem fieldPolynomial_smul (t : ℝ) (c : I → ℝ) {n : I → ℕ} (f : ∀ i, Fin (n i) → SpinTest N)
    (ω : Field N) :
    fieldPolynomial c f (t • ω) = fieldPolynomial (fun i => c i * t ^ n i) f ω := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,mul_assoc]

theorem continuous_smul_fluctuation (t : ℝ) (v : SpinSpace N) (r : Scale) :
    Continuous (fun σ => t • fluctuation v r σ) :=
  (continuous_const_smul t).comp (continuous_fluctuation v r)

theorem integral_smul_fluctuation (ν : ProbabilityMeasure (SpinConfiguration N)) (t : ℝ)
    (v : SpinSpace N) (r : Scale) {P : Field N → ℝ} (hP : Continuous P) :
    (∫ ω, P ω ∂(ν.map (fun σ => t • fluctuation v r σ)).toMeasure) =
      ∫ ω, P (t • ω) ∂(ν.map (fluctuation v r)).toMeasure := by
  have hc : Continuous fun ω : Field N => P (t • ω) := hP.comp (continuous_const_smul t)
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_smul_fluctuation t v r).measurable.aemeasurable
      hP.aestronglyMeasurable,
    integral_map (continuous_fluctuation v r).measurable.aemeasurable hc.aestronglyMeasurable]

theorem mixedMoment_smul_fluctuation (ν : ProbabilityMeasure (SpinConfiguration N)) (t : ℝ)
    (v : SpinSpace N) (r : Scale) {n : ℕ} (f : Fin n → SpinTest N) :
    mixedMoment (ν.map (fun σ => t • fluctuation v r σ)) f =
      t ^ n * mixedMoment (ν.map (fluctuation v r)) f := by
  rw [mixedMoment,integral_smul_fluctuation ν t v r (continuous_product f),mixedMoment,
    ← integral_const_mul]
  simp only [smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]

/-- The unscaled field is the case of the constant factor one. -/
theorem fieldLimit_one_smul {ι : Type} {l : Filter ι} {R : ι → Scale} {v : SpinSpace N}
    (hl : HasFieldLimit l (fun k => ν.map (fluctuation v (R k))) μ) :
    HasFieldLimit l (fun k => ν.map (fun σ => (1 : ℝ) • fluctuation v (R k) σ)) μ := by
  simpa only [one_smul] using hl

/-- Reflection positivity for a limit in arbitrary normalizations of the field. -/
theorem integral_reflectedPolynomial_nonneg_scaled {v : SpinSpace N} {R : ℕ → Scale} {s : ℕ → ℝ}
    (hr : ReflectionPositive ν.toMeasure H θ) (hΘ : Function.Involutive Θ)
    (hs : ∀ (r : Scale) x, samplePoint r (θ x) = Θ (samplePoint r x))
    (hl : HasFieldLimit atTop (fun k => ν.map (fun σ => s k • fluctuation v (R k) σ)) μ)
    (c : I → ℝ) {n : I → ℕ} (f g : ∀ i, Fin (n i) → SpinTest N)
    (hf : ∀ i j, HasCompactSupport (⇑(f i j)))
    (hH : ∀ᶠ k in atTop, ∀ i j x, x ∉ H → f i j (samplePoint (R k) x) = 0)
    (hg : ∀ i j y, g i j y = f i j (Θ y)) :
    0 ≤ ∫ ω, fieldPolynomial c f ω * fieldPolynomial c g ω ∂μ.toMeasure := by
  apply ge_of_tendsto (tendsto_integral_fieldPolynomial_mul hl c f c g)
  have hc : Continuous fun ω => fieldPolynomial c f ω * fieldPolynomial c g ω :=
    (continuous_fieldPolynomial c f).mul (continuous_fieldPolynomial c g)
  filter_upwards [hH] with k hk
  rw [integral_smul_fluctuation ν (s k) v (R k) hc]
  simp only [fieldPolynomial_smul]
  exact integral_reflectedPolynomial_nonneg_at_scale hr v (R k) hΘ (hs _) _ f g hf hk hg

/-- Reflection positivity survives any mixed-moment limit. Only the eventual
one-sided support of the sampled tests is needed along the sequence. -/
theorem integral_reflectedPolynomial_nonneg {v : SpinSpace N} {R : ℕ → Scale}
    (hr : ReflectionPositive ν.toMeasure H θ) (hΘ : Function.Involutive Θ)
    (hs : ∀ (r : Scale) x, samplePoint r (θ x) = Θ (samplePoint r x))
    (hl : HasFieldLimit atTop (fun k => ν.map (fluctuation v (R k))) μ)
    (c : I → ℝ) {n : I → ℕ} (f g : ∀ i, Fin (n i) → SpinTest N)
    (hf : ∀ i j, HasCompactSupport (⇑(f i j)))
    (hH : ∀ᶠ k in atTop, ∀ i j x, x ∉ H → f i j (samplePoint (R k) x) = 0)
    (hg : ∀ i j y, g i j y = f i j (Θ y)) :
    0 ≤ ∫ ω, fieldPolynomial c f ω * fieldPolynomial c g ω ∂μ.toMeasure :=
  integral_reflectedPolynomial_nonneg_scaled hr hΘ hs (fieldLimit_one_smul hl) c f g hf hH hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
