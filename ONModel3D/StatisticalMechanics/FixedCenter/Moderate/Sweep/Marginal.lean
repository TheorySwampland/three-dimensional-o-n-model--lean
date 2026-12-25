module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Smooth
public import Mathlib.MeasureTheory.Integral.Prod

/-! Averages over the coordinates outside a set, moderate.md, section 四: the calculus of
`base`, `marginal` and `expect` for the density of the readings in one coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory Function

instance uniform_probability : IsProbabilityMeasure uniform := ⟨by
  have h : ENNReal.ofReal (1 - -1) = 2 := by
    rw [show (1 - -1 : ℝ) = (2 : ℕ) by norm_num, ENNReal.ofReal_natCast]; rfl
  rw [uniform, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, h, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

theorem ae_uniform {p : ℝ → Prop} :
    (∀ᵐ y ∂uniform, p y) ↔ ∀ᵐ y ∂volume.restrict (Set.Ioc (-1 : ℝ) 1), p y := by
  rw [uniform, Measure.ae_ennreal_smul_measure_iff (by simp)]

theorem uniform_mem : ∀ᵐ y ∂uniform, y ∈ Set.Ioc (-1 : ℝ) 1 :=
  ae_uniform.2 (ae_restrict_mem measurableSet_Ioc)

theorem uniform_abs : ∀ᵐ y ∂uniform, |y| ≤ 1 :=
  uniform_mem.mono fun _ h => abs_le.2 ⟨h.1.le, h.2⟩

variable {I C : Type}

theorem Reads.mono {X : Type*} {S S' : Finset (I × C)} {f : Table I C → X} (h : Reads S f)
    (hs : S ⊆ S') : Reads S' f := fun z z' he => h z z' fun κ hκ => he κ (hs hκ)

variable [DecidableEq I] [DecidableEq C] {S : Finset (I × C)} {κ : I × C}

theorem Reads.update {X : Type*} {f : Table I C → X} (h : Reads S f) (hκ : κ ∉ S)
    (z : Table I C) (y : ℝ) : f (update z κ y) = f z :=
  h _ _ fun _ hi => update_of_ne (ne_of_mem_of_not_mem hi hκ) _ _

theorem Reads.piecewise {X : Type*} {f : Table I C → X} (h : Reads S f) (z u : Table I C) :
    f (S.piecewise z u) = f z := h _ _ fun _ hi => S.piecewise_eq_of_mem _ _ hi

theorem piecewise_congr {z z' : Table I C} (h : ∀ i ∈ S, z i = z' i) (u : Table I C) :
    S.piecewise z u = S.piecewise z' u := S.piecewise_congr h fun _ _ => rfl

theorem piecewise_insert_update (z u : Table I C) (y : ℝ) :
    (insert κ S).piecewise (update z κ y) u = update (S.piecewise z u) κ y := by
  rw [Finset.piecewise_insert, update_self]
  funext i
  by_cases hi : i = κ
  · subst hi; simp only [update_self]
  · simp only [update_of_ne hi, Finset.piecewise]

omit [DecidableEq I] [DecidableEq C] in
theorem Cube.apply_mem {z : Table I C} (h : Cube z) (κ : I × C) : z κ ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.1 (h κ)

theorem Cube.update {z : Table I C} (h : Cube z) {y : ℝ} (hy : |y| ≤ 1) :
    Cube (update z κ y) := fun i => by
  by_cases hi : i = κ
  · subst hi; rwa [update_self]
  · rw [update_of_ne hi]; exact h i

theorem Cube.piecewise {z u : Table I C} (hz : Cube z) (hu : Cube u) :
    Cube (S.piecewise z u) := fun i => by
  by_cases hi : i ∈ S
  · rw [S.piecewise_eq_of_mem _ _ hi]; exact hz i
  · rw [S.piecewise_eq_of_notMem _ _ hi]; exact hu i

theorem measurable_piecewise (S : Finset (I × C)) :
    Measurable fun p : Table I C × Table I C => S.piecewise p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i ∈ S
  · simp only [S.piecewise_eq_of_mem _ _ hi]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [S.piecewise_eq_of_notMem _ _ hi]
    exact (measurable_pi_apply i).comp measurable_snd

theorem measurable_update_pair (κ : I × C) :
    Measurable fun p : Table I C × ℝ => update p.1 κ p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i = κ
  · subst hi; simpa only [update_self] using measurable_snd
  · simp only [update_of_ne hi]
    exact (measurable_pi_apply i).comp measurable_fst

variable [Fintype I] [Fintype C]

instance base_probability : IsProbabilityMeasure (base I C) :=
  Measure.pi.instIsProbabilityMeasure _

omit [DecidableEq I] [DecidableEq C] in
theorem ae_cube : ∀ᵐ z ∂base I C, Cube z := ae_all_iff.2 fun κ =>
  (measurePreserving_eval (fun _ : I × C => uniform) κ).quasiMeasurePreserving.ae uniform_abs

/-- Resampling the coordinates outside `S` keeps the uniform law. -/
theorem piecewise_preserving (S : Finset (I × C)) :
    MeasurePreserving (fun p : Table I C × Table I C => S.piecewise p.1 p.2)
      ((base I C).prod (base I C)) (base I C) := by
  have h1 (i : I × C) : MeasurePreserving (fun p : ℝ × ℝ => if i ∈ S then p.1 else p.2)
      (uniform.prod uniform) uniform := by
    by_cases h : i ∈ S
    · simpa only [h, ite_true] using measurePreserving_fst
    · simpa only [h, ite_false] using measurePreserving_snd
  have h2 := measurePreserving_pi (fun _ : I × C => uniform.prod uniform) (fun _ => uniform) h1
  have h3 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (I × C)
    (fun _ => uniform) (fun _ => uniform)).symm _
  exact h2.comp h3

/-- Resampling one coordinate keeps the uniform law. -/
theorem update_preserving (κ : I × C) :
    MeasurePreserving (fun p : Table I C × ℝ => update p.1 κ p.2)
      ((base I C).prod uniform) (base I C) := by
  have h1 := (MeasurePreserving.id (base I C)).prod
    (measurePreserving_eval (fun _ : I × C => uniform) κ)
  refine ⟨measurable_update_pair κ, ?_⟩
  have h2 : (base I C).prod uniform = Measure.map (Prod.map id (Function.eval κ))
      ((base I C).prod (base I C)) := h1.map_eq.symm
  rw [h2, Measure.map_map (measurable_update_pair κ) h1.measurable]
  refine Eq.trans ?_ (piecewise_preserving (I := I) (C := C) {κ}ᶜ).map_eq
  congr 1
  funext p
  rw [Finset.piecewise_compl, Finset.piecewise_singleton]
  rfl

theorem integrable_piecewise (S : Finset (I × C)) {f : Table I C → ℝ}
    (hf : Integrable f (base I C)) : Integrable
      (fun p : Table I C × Table I C => f (S.piecewise p.1 p.2)) ((base I C).prod (base I C)) :=
  ((piecewise_preserving S).integrable_comp hf.aestronglyMeasurable).2 hf

variable {f g ρ F G : Table I C → ℝ}

theorem integrable_marginal (S : Finset (I × C)) (hf : Integrable f (base I C)) :
    Integrable (marginal S f) (base I C) := (integrable_piecewise S hf).integral_prod_left

theorem integral_marginal (S : Finset (I × C)) (hf : Integrable f (base I C)) :
    ∫ z, marginal S f z ∂base I C = ∫ z, f z ∂base I C := by
  have h := integral_map (μ := (base I C).prod (base I C)) (measurable_piecewise S).aemeasurable
    (f := f) (by rw [(piecewise_preserving S).map_eq]; exact hf.aestronglyMeasurable)
  rw [(piecewise_preserving S).map_eq] at h
  exact (h.trans (integral_prod _ (integrable_piecewise S hf))).symm

theorem measurable_marginal (S : Finset (I × C)) (hf : Measurable f) :
    Measurable (marginal S f) :=
  (hf.comp (measurable_piecewise S)).stronglyMeasurable.integral_prod_right'.measurable

theorem reads_marginal (S : Finset (I × C)) (f : Table I C → ℝ) : Reads S (marginal S f) :=
  fun z z' h => by simp only [marginal, piecewise_congr h]

theorem reads_expect (ρ : Table I C → ℝ) (S : Finset (I × C)) (f : Table I C → ℝ) :
    Reads S (expect ρ S f) := fun z z' h => by
  simp only [expect, reads_marginal S _ z z' h]

theorem marginal_mul (hG : Reads S G) (f : Table I C → ℝ) (z : Table I C) :
    marginal S (fun y => G y * f y) z = G z * marginal S f z := by
  simp only [marginal, hG.piecewise, integral_const_mul]

/-- A reading of the coordinates in `S` comes out of the conditional mean. -/
theorem expect_mul (hG : Reads S G) (F : Table I C → ℝ) (z : Table I C) :
    expect ρ S (fun y => G y * F y) z = G z * expect ρ S F z := by
  simp only [expect, mul_assoc, marginal_mul hG, mul_div_assoc]

/-- Only the values at the points `S.piecewise z u` matter. -/
theorem expect_congr {z : Table I C}
    (h : ∀ u, f (S.piecewise z u) = g (S.piecewise z u)) : expect ρ S f z = expect ρ S g z := by
  simp only [expect, marginal, h]

theorem marginal_univ (f : Table I C → ℝ) (z : Table I C) : marginal Finset.univ f z = f z := by
  simp [marginal]

theorem expect_univ {z : Table I C} (h : ρ z ≠ 0) : expect ρ Finset.univ F z = F z := by
  simp only [expect, marginal_univ, mul_div_cancel_right₀ _ h]

theorem Tame.fiber (hf : Tame f) {z : Table I C} (hz : Cube z) :
    Integrable (fun u => f (S.piecewise z u)) (base I C) := by
  obtain ⟨K, hK⟩ := hf.bounded
  exact Integrable.of_bound (hf.measurable.comp
    ((measurable_piecewise S).comp measurable_prodMk_left)).aestronglyMeasurable K
      (ae_cube.mono fun u hu => hK _ (hz.piecewise hu))

omit [DecidableEq I] [DecidableEq C] in
theorem Tame.integrable_base (hf : Tame f) : Integrable f (base I C) := by
  obtain ⟨K, hK⟩ := hf.bounded
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable K (ae_cube.mono hK)

omit [DecidableEq I] [DecidableEq C] in
theorem Density.tame {D : Data I C} {floor : I → Table I C → ℝ} (h : Density D ρ floor) :
    Tame ρ := by
  obtain ⟨K, hK⟩ := h.bounded
  exact ⟨h.measurable, K, fun z _ => by rw [abs_of_nonneg (h.nonneg z)]; exact hK z⟩

theorem marginal_add (hf : Tame f) (hg : Tame g) {z : Table I C} (hz : Cube z) :
    marginal S (fun y => f y + g y) z = marginal S f z + marginal S g z :=
  integral_add (hf.fiber hz) (hg.fiber hz)

theorem marginal_const_mul (c : ℝ) (f : Table I C → ℝ) (z : Table I C) :
    marginal S (fun y => c * f y) z = c * marginal S f z :=
  marginal_mul (G := fun _ => c) (fun _ _ _ => rfl) f z

theorem expect_const_mul (c : ℝ) (F : Table I C → ℝ) (z : Table I C) :
    expect ρ S (fun y => c * F y) z = c * expect ρ S F z :=
  expect_mul (G := fun _ => c) (fun _ _ _ => rfl) F z

theorem expect_add (hρ : Tame ρ) (hF : Tame F) (hG : Tame G) {z : Table I C} (hz : Cube z) :
    expect ρ S (fun y => F y + G y) z = expect ρ S F z + expect ρ S G z := by
  simp only [expect, add_mul, marginal_add (hF.mul hρ) (hG.mul hρ) hz, add_div]

theorem expect_sub (hρ : Tame ρ) (hF : Tame F) (hG : Tame G) {z : Table I C} (hz : Cube z) :
    expect ρ S (fun y => F y - G y) z = expect ρ S F z - expect ρ S G z := by
  have h := expect_add (S := S) hρ hF (hG.const_mul (-1)) hz
  rw [expect_const_mul] at h
  simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using h

theorem marginal_nonneg (h : ∀ z, 0 ≤ ρ z) (z : Table I C) : 0 ≤ marginal S ρ z :=
  integral_nonneg fun _ => h _

/-- A bound on the cube passes to the averages with a weight. -/
theorem abs_marginal_le (hρ : Tame ρ) (h0 : ∀ z, 0 ≤ ρ z) {K : ℝ}
    (hK : ∀ z, Cube z → |F z| ≤ K) {z : Table I C} (hz : Cube z) :
    |marginal S (fun y => F y * ρ y) z| ≤ K * marginal S ρ z := by
  rw [← marginal_const_mul]
  change ‖∫ u, F (S.piecewise z u) * ρ (S.piecewise z u) ∂base I C‖ ≤ _
  refine norm_integral_le_of_norm_le ((hρ.const_mul K).fiber hz) (ae_cube.mono fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 _)]
  exact mul_le_mul_of_nonneg_right (hK _ (hz.piecewise hu)) (h0 _)

theorem abs_expect_le (hρ : Tame ρ) (h0 : ∀ z, 0 ≤ ρ z) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z, Cube z → |F z| ≤ K) {z : Table I C} (hz : Cube z) :
    |expect ρ S F z| ≤ K := by
  rw [expect, abs_div, abs_of_nonneg (marginal_nonneg h0 z)]
  exact div_le_of_le_mul₀ (marginal_nonneg h0 z) hK0 (abs_marginal_le hρ h0 hK hz)

theorem Tame.marginal (hf : Tame f) (S : Finset (I × C)) : Tame (marginal S f) := by
  obtain ⟨K, hK⟩ := hf.bounded
  refine ⟨measurable_marginal S hf.measurable, K, fun z hz => ?_⟩
  have h := abs_marginal_le (S := S) (Tame.const 1) (fun _ => zero_le_one) hK hz
  simpa [Sweep.marginal] using h

/-- Conditional means are measurable, and bounded on the cube. -/
theorem Tame.expect (hF : Tame F) (hρ : Tame ρ) (h0 : ∀ z, 0 ≤ ρ z) (S : Finset (I × C)) :
    Tame (expect ρ S F) := by
  obtain ⟨K, hK⟩ := hF.bounded
  exact ⟨(measurable_marginal S (hF.mul hρ).measurable).div (measurable_marginal S hρ.measurable),
    |K|, fun z hz => abs_expect_le hρ h0 (abs_nonneg K)
      (fun y hy => (hK y hy).trans (le_abs_self K)) hz⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
