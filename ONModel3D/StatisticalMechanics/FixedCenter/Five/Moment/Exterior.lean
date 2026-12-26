module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle
import Mathlib.MeasureTheory.Integral.Prod

/-! Oscillation of the exterior interaction under single-site resampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory LeeYang PhaseDiagram
open Moderate.Coupling (Distinct both outer share inner_share)
open scoped InnerProductSpace unitInterval

theorem compact_mul {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} {F G : Ω → ℝ}
    (hf : Continuous F) (hg : Integrable G μ) : Integrable (fun x => F x * G x) μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (hg.mul_bdd hf.aestronglyMeasurable (.of_forall fun x => hC x (Set.mem_univ _))).congr
    (.of_forall fun _ => mul_comm _ _)

variable {N : ℕ+} {a b c d : Fin N}

theorem outer_le (h : Distinct a b c d) (s t : Spin N) : |outer a b c d s t| ≤ 1 := by
  have he : ⟪(share h (s,1,1,1)).val, (share h (t,0,1,1)).val⟫_ℝ = outer a b c d s t := by
    rw [inner_share]
    simp
  rw [← he]
  simpa [norm_eq_of_mem_sphere] using
    abs_real_inner_le_norm (share h (s,1,1,1)).val (share h (t,0,1,1)).val

variable {V E : Type} [Fintype E] [DecidableEq V] {u v : E → V} {J : E → ℝ} {D : ℝ}

theorem exterior_le (ha : Distinct a b c d) (h : Network u v J D)
    {η ξ : V → Spin N} (i : V) (he : ∀ j, j ≠ i → η j = ξ j) :
    Real.exp (exterior a b c d u v J η) ≤
      Real.exp (2*D) * Real.exp (exterior a b c d u v J ξ) := by
  rw [← Real.exp_add, Real.exp_le_exp, exterior, exterior]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (h.degree i) zero_le_two) _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs with hi
  · have h₁ := mul_le_mul_of_nonneg_left
      (abs_le.mp (outer_le ha (η (u e)) (η (v e)))).2 (h.strength e)
    have h₂ := mul_le_mul_of_nonneg_left
      (abs_le.mp (outer_le ha (ξ (u e)) (ξ (v e)))).1 (h.strength e)
    linarith only [h₁,h₂]
  · rw [not_or] at hi
    rw [he _ hi.1, he _ hi.2, mul_zero, zero_add]

theorem total_update (a b c d : Fin N) (η : V → Spin N) (i : V) (x : Spin N) :
    total a b c d (Function.update η i x) = Function.update (total a b c d η) i (both a b c d x) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [total]
  · simp [total, Function.update_of_ne hj]

private theorem sandwich {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} {F G W : Ω → ℝ} {c L : ℝ}
    (hf : Integrable F μ) (hg : Integrable G μ) (hw : Continuous W) (hc : 0 ≤ c) (hl : 0 ≤ L)
    (hp : ∀ᵐ x ∂μ, 0 ≤ F x) (hq : ∀ᵐ x ∂μ, 0 ≤ G x)
    (hu : ∀ x, W x ≤ L*c) (hv : ∀ x, c ≤ L*W x) (he : (∫ x, F x ∂μ) ≤ ∫ x, G x ∂μ) :
    (∫ x, W x * F x ∂μ) ≤ L ^ 2 * ∫ x, W x * G x ∂μ := by
  have h₁ := integral_mono_ae (compact_mul hw hf) (hf.const_mul (L*c))
    (hp.mono fun x hx => mul_le_mul_of_nonneg_right (hu x) hx)
  have h₂ := integral_mono_ae (hg.const_mul c) ((compact_mul hw hg).const_mul L)
    (hq.mono fun x hx => (mul_le_mul_of_nonneg_right (hv x) hx).trans_eq (mul_assoc _ _ _))
  rw [integral_const_mul] at h₁
  rw [integral_const_mul, integral_const_mul] at h₂
  refine h₁.trans ((mul_le_mul_of_nonneg_left he (mul_nonneg hl hc)).trans ?_)
  rw [sq, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ hl

variable [Fintype V]

/-- A comparison with one radius resampled under its unweighted law costs
at most two exterior oscillation factors. -/
theorem resample_le (ha : Distinct a b c d) (h : Network u v J D) (i : V)
    {F G : (V → ℝ) → ℝ}
    (hf : Integrable (fun η => F (total a b c d η)) (prior V N))
    (hg : Integrable (fun η => G (total a b c d η)) (prior V N))
    (hp : ∀ y, Split.Box y → 0 ≤ F y) (hq : ∀ y, Split.Box y → 0 ≤ G y)
    (he : ∀ y, Split.Box y →
      (∫ x, F (Function.update y i (both a b c d x)) ∂sphereLaw N) ≤
        ∫ x, G (Function.update y i (both a b c d x)) ∂sphereLaw N) :
    (∫ η, Real.exp (exterior a b c d u v J η) * F (total a b c d η) ∂prior V N) ≤
      Real.exp (2*D) ^ 2 *
        ∫ η, Real.exp (exterior a b c d u v J η) * G (total a b c d η) ∂prior V N := by
  have hw := (continuous_exterior a b c d u v J).rexp
  have hu := Stiffness.Mark.measurePreserving_update (sphereLaw N) i
  have hF := compact_mul hw hf
  have hG := compact_mul hw hg
  rw [Stiffness.Mark.integral_resample (sphereLaw N) i hF,
    Stiffness.Mark.integral_resample (sphereLaw N) i hG, ← integral_const_mul]
  refine integral_mono_ae (hu.integrable_comp_of_integrable hF).integral_prod_left
    ((hu.integrable_comp_of_integrable hG).integral_prod_left.const_mul _) ?_
  filter_upwards [ae_box (V := V) ha, (hu.integrable_comp_of_integrable hf).prod_right_ae,
    (hu.integrable_comp_of_integrable hg).prod_right_ae] with η hη hf' hg'
  have hm : ∀ᵐ x ∂sphereLaw N, Split.Box (total a b c d (Function.update η i x)) := by
    filter_upwards [ae_both_pos ha] with x hx
    refine ⟨fun j => ?_, (total_mem ha _).2⟩
    rw [total_update]
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact hx
    · rw [Function.update_of_ne hj]
      exact hη.pos j
  have hc : Continuous fun x => Real.exp (exterior a b c d u v J (Function.update η i x)) :=
    hw.comp (continuous_const.update _ continuous_id)
  refine sandwich hf' hg' hc (Real.exp_pos (exterior a b c d u v J η)).le (Real.exp_pos _).le
    (hm.mono fun x hx => hp _ hx) (hm.mono fun x hx => hq _ hx)
    (fun _ => exterior_le ha h i (fun _ hj => Function.update_of_ne hj _ _))
    (fun _ => exterior_le ha h i (fun _ hj => (Function.update_of_ne hj _ _).symm)) ?_
  simpa only [Function.comp_apply, total_update] using he _ hη

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
