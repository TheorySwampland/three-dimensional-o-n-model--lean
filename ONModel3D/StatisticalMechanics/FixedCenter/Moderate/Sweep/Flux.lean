module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Line
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The weak derivative of the averages in one coordinate, moderate.md, section 四: when
`w' * B + w * a` has mean zero for all smooth `w` of the coordinates in `S`, then `B` is the
negative of the integral of `a` over the larger values of the coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory Function Set
open scoped ContDiff

theorem integral_uniform (f : ℝ → ℝ) :
    ∫ y, f y ∂uniform = 2⁻¹ * ∫ y in Ioc (-1 : ℝ) 1, f y := by
  rw [uniform, integral_smul_measure]
  simp

theorem primitive_eq (p : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioc (-1 : ℝ) 1) :
    ∫ s in (-1)..y, p s = 2 * ∫ s, (if s < y then p s else 0) ∂uniform := by
  have h : (fun s => if s < y then p s else 0) = (Iio y).indicator p := rfl
  rw [integral_uniform, h, setIntegral_indicator measurableSet_Iio,
    intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo,
    show Ioc (-1 : ℝ) 1 ∩ Iio y = Ioo (-1) y from Set.ext fun s =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hy.2⟩, h.2⟩⟩]
  ring

theorem tail_eq (p : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioc (-1 : ℝ) 1) :
    2 * ∫ y, (if t < y then p y else 0) ∂uniform =
      ∫ y in t..1, (Ioc (-1 : ℝ) 1).indicator p y := by
  have h : (fun y => if t < y then p y else 0) = (Ioi t).indicator p := rfl
  rw [integral_uniform, h, setIntegral_indicator measurableSet_Ioi,
    intervalIntegral.integral_of_le ht.2, setIntegral_indicator measurableSet_Ioc,
    show Ioc (-1 : ℝ) 1 ∩ Ioi t = Ioc t 1 ∩ Ioc (-1) 1 from Set.ext fun s =>
      ⟨fun h => ⟨⟨h.2, h.1.2⟩, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩]
  ring

/-- Fubini's theorem on the triangle. -/
theorem integral_primitive_mul {p q : ℝ → ℝ} (hp : Integrable p uniform)
    (hq : Integrable q uniform) : ∫ y, (∫ s in (-1)..y, p s) * q y ∂uniform =
      ∫ s, p s * (2 * ∫ y, (if s < y then q y else 0) ∂uniform) ∂uniform := by
  have h1 : Integrable (uncurry fun s y => if s < y then p s * q y else 0)
      (uniform.prod uniform) :=
    (hp.mul_prod hq).indicator (measurableSet_lt measurable_fst measurable_snd)
  have h2 := integral_integral_swap h1
  have h3 : ∫ y, (∫ s in (-1)..y, p s) * q y ∂uniform =
      ∫ y, 2 * ∫ s, (if s < y then p s * q y else 0) ∂uniform ∂uniform := by
    refine integral_congr_ae (uniform_mem.mono fun y hy => ?_)
    simp only [primitive_eq p hy, mul_assoc, ← integral_mul_const, ite_mul, zero_mul]
  rw [h3, integral_const_mul, ← h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [mul_left_comm (p s), ← integral_const_mul (p s), mul_ite, mul_zero]

variable {I C : Type} [Fintype I] [Fintype C]

theorem tame_of_continuous {f : Table I C → ℝ} (hf : Continuous f) : Tame f := by
  have h : IsCompact {z : Table I C | Cube z} := by
    have h1 := isCompact_univ_pi fun _ : I × C => isCompact_Icc (a := (-1 : ℝ)) (b := 1)
    refine h1.of_isClosed_subset ?_ fun z hz κ _ => abs_le.1 (hz κ)
    simp only [Cube, ofPred_forall]
    exact isClosed_iInter fun κ => isClosed_le (continuous_apply κ).abs continuous_const
  obtain ⟨K, hK⟩ := h.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable, K, hK⟩

theorem Tame.mul_integrable {f g : Table I C → ℝ} (hf : Tame f) (hg : Integrable g (base I C)) :
    Integrable (fun z => f z * g z) (base I C) := by
  obtain ⟨K, hK⟩ := hf.bounded
  exact hg.bdd_mul hf.measurable.aestronglyMeasurable (ae_cube.mono hK)

variable [DecidableEq I] [DecidableEq C] {S : Finset (I × C)} {κ : I × C} {a B : Table I C → ℝ}

omit [Fintype I] [Fintype C] in
theorem Tame.line {f : Table I C → ℝ} (hf : Tame f) {z : Table I C} (hz : Cube z) :
    Integrable (fun y => f (update z κ y)) uniform := by
  obtain ⟨K, hK⟩ := hf.bounded
  exact Integrable.of_bound (hf.measurable.comp (measurable_update z)).aestronglyMeasurable K
    (uniform_abs.mono fun y hy => hK _ (hz.update hy))

/-- The integral of `a` over the values of the coordinate `κ` above the present one. -/
def tail (κ : I × C) (a : Table I C → ℝ) (z : Table I C) : ℝ :=
  2 * ∫ y, (if z κ < y then a (update z κ y) else 0) ∂uniform

omit [Fintype I] [Fintype C] in
theorem tail_update (a : Table I C → ℝ) (z : Table I C) (t : ℝ) : tail κ a (update z κ t) =
    2 * ∫ y, (if t < y then a (update z κ y) else 0) ∂uniform := by
  simp only [tail, update_self, update_idem]

omit [Fintype I] [Fintype C] in
theorem reads_tail (hκ : κ ∈ S) (ha : Reads S a) : Reads S (tail κ a) := fun z z' h => by
  have h1 (y : ℝ) : a (update z κ y) = a (update z' κ y) := ha _ _ fun i hi => by
    by_cases hi' : i = κ
    · subst hi'; simp only [update_self]
    · simp only [update_of_ne hi', h i hi]
  simp only [tail, h κ hκ, h1]

theorem integrable_tail (κ : I × C) (hm : Measurable a) (ha : Integrable a (base I C)) :
    Integrable (tail κ a) (base I C) := by
  have h1 := integrable_update κ ha.abs
  have h2 : Measurable fun p : Table I C × ℝ => if p.1 κ < p.2 then a (update p.1 κ p.2) else 0 :=
    Measurable.ite (measurableSet_lt ((measurable_pi_apply κ).comp measurable_fst) measurable_snd)
      (hm.comp (measurable_update_pair κ)) measurable_const
  refine Integrable.const_mul (Integrable.mono' h1.integral_prod_left
    h2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_) 2
  filter_upwards [h1.prod_right_ae] with z hz
  refine norm_integral_le_of_norm_le hz (ae_of_all _ fun y => ?_)
  split_ifs
  · exact le_rfl
  · simp

omit [Fintype I] [Fintype C] in
theorem continuous_update_pair (κ : I × C) :
    Continuous fun p : Table I C × ℝ => update p.1 κ p.2 :=
  continuous_fst.update κ continuous_snd

/-- The primitive in the coordinate `κ` is smooth. -/
theorem smooth_primitive {W : Table I C → ℝ} (hW : Continuous W) (κ : I × C) :
    Smooth κ (fun z => ∫ s in (-1)..(z κ), W (update z κ s)) W := by
  refine ⟨tame_of_continuous ?_, tame_of_continuous hW, fun z => ?_⟩
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z s => W (update z κ s)) (hW.comp (continuous_update_pair κ)) (continuous_apply κ)
  · simp only [update_idem, update_self]
    have h := (hW.comp (continuous_const.update κ continuous_id :
      Continuous fun s : ℝ => update z κ s)).integral_hasStrictDerivAt (-1) (z κ)
    simpa only [comp_def, id, update_eq_self] using h.hasDerivAt

/-- Averages of test functions are smooth. -/
theorem smooth_marginal {g : Table I C → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hκ : κ ∈ S) : ∃ g', Smooth κ (marginal S g) g' := by
  have h1 := hg.continuous
  have h2 : Continuous fun v => fderiv ℝ g v (Pi.single κ 1) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous h1
  obtain ⟨L, hL⟩ := (hc.fderiv_apply (𝕜 := ℝ) (Pi.single κ 1)).exists_bound_of_continuous h2
  refine ⟨marginal S fun v => fderiv ℝ g v (Pi.single κ 1),
    (tame_of_continuous h1).marginal S, (tame_of_continuous h2).marginal S, fun z => ?_⟩
  have m1 (z : Table I C) : Measurable fun u : Table I C => S.piecewise z u :=
    (measurable_piecewise S).comp measurable_prodMk_left
  have h3 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := base I C) (s := univ)
    (F := fun t u => g (S.piecewise (update z κ t) u))
    (F' := fun t u => fderiv ℝ g (S.piecewise (update z κ t) u) (Pi.single κ 1))
    (x₀ := z κ) (bound := fun _ => L) Filter.univ_mem
    (.of_forall fun t => (h1.measurable.comp (m1 _)).aestronglyMeasurable)
    (Integrable.of_bound (h1.measurable.comp (m1 _)).aestronglyMeasurable K
      (ae_of_all _ fun u => hK _))
    (h2.measurable.comp (m1 _)).aestronglyMeasurable
    (ae_of_all _ fun u t _ => hL _) (integrable_const L)
    (ae_of_all _ fun u t _ => by
      simp only [← S.update_piecewise_of_mem _ _ hκ]
      exact ((hg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_update _ κ t))).2
  simp only [update_eq_self] at h3
  exact h3

/-- The weak derivative: `B` is the negative of the integral of `a` from above. -/
theorem ae_eq_tail (hκ : κ ∈ S) (ma : Measurable a) (ha : Integrable a (base I C))
    (hB : Integrable B (base I C)) (ra : Reads S a) (rB : Reads S B)
    (h : ∀ w w' w'' : Table I C → ℝ, Smooth κ w w' → Smooth κ w' w'' → Reads S w → Reads S w' →
      ∫ z, (w' z * B z + w z * a z) ∂base I C = 0) :
    ∀ᵐ z ∂base I C, B z = -tail κ a z := by
  have it := integrable_tail κ ma ha
  have key : ∀ᵐ z ∂base I C, B z + tail κ a z = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hB.add it).locallyIntegrable
      fun g hg hc => ?_
    obtain ⟨g', hs⟩ := smooth_marginal (S := S) hg hc hκ
    obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hg.continuous
    have cW := continuous_marginal hg.continuous hK S
    have hp := smooth_primitive cW κ
    have rW := reads_marginal S g
    have tg := tame_of_continuous hg.continuous
    have rw : Reads S fun z => ∫ s in (-1)..(z κ), marginal S g (update z κ s) := fun z z' h' => by
      have h1 (y : ℝ) : marginal S g (update z κ y) = marginal S g (update z' κ y) :=
        rW _ _ fun i hi => by
          by_cases hi' : i = κ
          · subst hi'; simp only [update_self]
          · simp only [update_of_ne hi', h' i hi]
      simp only [h1, h' κ hκ]
    have h0 := h _ _ g' hp hs rw rW
    have e1 : ∫ z, g z • (B z + tail κ a z) ∂base I C =
        ∫ z, (marginal S g z * B z + marginal S g z * tail κ a z) ∂base I C := by
      have h1 := integral_marginal S (tg.mul_integrable (hB.add it))
      refine h1.symm.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
      have h2 := marginal_mul (S := S) (G := fun z => B z + tail κ a z)
        (fun z z' h' => by simp only [rB z z' h', reads_tail hκ ra z z' h']) g z
      simp only [mul_comm _ (g _)] at h2
      exact h2.trans (by ring)
    have e2 : ∫ z, (∫ s in (-1)..(z κ), marginal S g (update z κ s)) * a z ∂base I C =
        ∫ z, marginal S g z * tail κ a z ∂base I C := by
      rw [← integral_update κ (hp.tame.mul_integrable ha),
        ← integral_update κ (hp.tame'.mul_integrable it)]
      refine integral_congr_ae ?_
      filter_upwards [ae_cube, (integrable_update κ ha).prod_right_ae] with z hz hz'
      simp only [update_idem, update_self, tail_update]
      exact integral_primitive_mul (hp.tame'.line hz) hz'
    rw [e1, integral_add (hp.tame'.mul_integrable hB) (hp.tame'.mul_integrable it), ← e2,
      ← integral_add (hp.tame'.mul_integrable hB) (hp.tame.mul_integrable ha)]
    exact h0
  exact key.mono fun z hz => eq_neg_of_add_eq_zero_left hz

variable {D : Data I C} {ρ F : Table I C → ℝ} {floor : I → Table I C → ℝ}

omit [DecidableEq I] [DecidableEq C] in
theorem Density.integral_weight (hρ : Density D ρ floor) (f : Table I C → ℝ) :
    ∫ z, f z ∂D.law = ∫ z, f z * ρ z ∂base I C := by
  rw [hρ.law_eq, integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hρ.nonneg _), smul_eq_mul, mul_comm]

omit [DecidableEq I] [DecidableEq C] in
theorem Density.integrable_weight (hρ : Density D ρ floor) {f : Table I C → ℝ} :
    Integrable f D.law ↔ Integrable (fun z => f z * ρ z) (base I C) := by
  rw [hρ.law_eq, integrable_withDensity_iff hρ.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hρ.nonneg _)]

/-- Where the averaged density vanishes, every average with this weight vanishes. -/
theorem Density.marginal_zero (hρ : Density D ρ floor) {z : Table I C} (hz : Cube z)
    (h : marginal S ρ z = 0) (G : Table I C → ℝ) : marginal S (fun y => G y * ρ y) z = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => hρ.nonneg _) (hρ.tame.fiber hz)).1 h
  exact integral_eq_zero_of_ae (h1.mono fun u hu => by simp only [Pi.zero_apply] at hu ⊢; simp [hu])

theorem Density.mul_expect (hρ : Density D ρ floor) {z : Table I C} (hz : Cube z)
    (G : Table I C → ℝ) :
    marginal S ρ z * expect ρ S G z = marginal S (fun y => G y * ρ y) z := by
  by_cases h : marginal S ρ z = 0
  · rw [h, zero_mul, hρ.marginal_zero hz h]
  · rw [expect, mul_div_cancel₀ _ h]

theorem Density.tame_expect (hρ : Density D ρ floor) (hF : Tame F) (S : Finset (I × C)) :
    Tame (expect ρ S F) := hF.expect hρ.tame hρ.nonneg S

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
