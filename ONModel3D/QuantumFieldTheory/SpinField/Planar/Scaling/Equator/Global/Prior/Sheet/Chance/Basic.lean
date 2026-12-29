module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Random variables whose positive part has integral at most a power
of the probability on every event. Such bounds add, survive a change of
the exponent, and hold whenever the exponential is normalized. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open MeasureTheory Set

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F G : Ω → ℝ} {C D δ ε : ℝ}

structure Tame (μ : Measure Ω) (F : Ω → ℝ) (C δ : ℝ) : Prop where
  finite : Integrable F μ
  event : ∀ e, MeasurableSet e → (∫ ω in e, max (F ω) 0 ∂μ) ≤ C * μ.real e ^ δ

namespace Tame

theorem add (hf : Tame μ F C δ) (hg : Tame μ G D δ) : Tame μ (fun ω => F ω + G ω) (C+D) δ := by
  refine ⟨hf.finite.add hg.finite,fun e he => ?_⟩
  have hi : Integrable (fun ω => max (F ω) 0) μ := hf.finite.sup (integrable_const (0:ℝ))
  have hj : Integrable (fun ω => max (G ω) 0) μ := hg.finite.sup (integrable_const (0:ℝ))
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hf.event e he) (hg.event e he))
  rw [← integral_add hi.restrict hj.restrict]
  exact integral_mono ((hf.finite.add hg.finite).sup (integrable_const (0:ℝ))).restrict
    (hi.restrict.add hj.restrict) fun _ => max_le
      (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem zero : Tame μ (fun _ => 0) 0 δ := ⟨integrable_const _,fun e _ => by simp⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} (h : ∀ i ∈ s, Tame μ (F i) C δ) :
    Tame μ (fun ω => ∑ i ∈ s, F i ω) (s.card * C) δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (μ := μ) (δ := δ)
  | insert a s ha ih =>
    have hs := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
    convert hs using 1
    push_cast
    ring

theorem mono (h : Tame μ F C δ) (hC : C ≤ D) (hd : 0 ≤ D) (hδ : ε ≤ δ) (hε : 0 < ε) :
    Tame μ F D ε := by
  refine ⟨h.finite,fun e he => (h.event e he).trans ?_⟩
  refine mul_le_mul hC ?_ (by positivity) hd
  rcases (measureReal_nonneg (μ := μ) (s := e)).eq_or_lt with h₀|h₀
  · rw [← h₀,Real.zero_rpow hε.ne',Real.zero_rpow (hε.trans_le hδ).ne']
  exact Real.rpow_le_rpow_of_exponent_ge h₀ measureReal_le_one hδ

theorem dominate (h : Tame μ G C δ) (hf : Integrable F μ) (hh : ∀ᵐ ω ∂μ, F ω ≤ G ω) :
    Tame μ F C δ := by
  refine ⟨hf,fun e he => le_trans ?_ (h.event e he)⟩
  refine integral_mono_ae (hf.sup (integrable_const (0:ℝ))).restrict
    (h.finite.sup (integrable_const (0:ℝ))).restrict ?_
  exact (ae_restrict_of_ae hh).mono fun ω hω => max_le_max hω le_rfl

theorem pull {ν : Measure Ω'} [IsProbabilityMeasure ν] {g : Ω' → Ω} (hg : MeasurePreserving g ν μ)
    (hf : Integrable F μ) (h : Tame ν (fun ω => F (g ω)) C δ) : Tame μ F C δ := by
  refine ⟨hf,fun e he => ?_⟩
  have hm : AEStronglyMeasurable (fun ω => max (F ω) 0) (ν.map g) := by
    rw [hg.map_eq]
    exact (hf.sup (integrable_const (0:ℝ))).aestronglyMeasurable
  have h₁ := setIntegral_map (μ := ν) he hm hg.measurable.aemeasurable
  rw [hg.map_eq] at h₁
  rw [h₁,← hg.measureReal_preimage he.nullMeasurableSet]
  exact h.event _ (hg.measurable he)

private theorem tangent (x t : ℝ) (ht : 0 < t) : max x 0 ≤ t * Real.exp x + t⁻¹ := by
  refine max_le ?_ (by positivity)
  have h := Real.add_one_le_exp (x + Real.log t)
  rw [Real.exp_add,Real.exp_log ht] at h
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hl
  linarith

/-- A normalized exponential controls every event. -/
theorem of_exp (hf : Integrable F μ) (hi : Integrable (fun ω => Real.exp (F ω)) μ)
    (h : (∫ ω, Real.exp (F ω) ∂μ) = 1) : Tame μ F 2 (1/2) := by
  refine ⟨hf,fun e _ => ?_⟩
  rcases (measureReal_nonneg (μ := μ) (s := e)).eq_or_lt with h₀|h₀
  · have hz := (measureReal_eq_zero_iff (measure_ne_top μ e)).mp h₀.symm
    rw [Measure.restrict_eq_zero.mpr hz,integral_zero_measure]
    positivity
  rw [← Real.sqrt_eq_rpow]
  let t := √(μ.real e)
  have ht : 0 < t := Real.sqrt_pos.mpr h₀
  have hm : μ.real e = t^2 := (Real.sq_sqrt h₀.le).symm
  have hp := (setIntegral_le_integral (s := e) hi
    (ae_of_all _ fun ω => (Real.exp_pos (F ω)).le)).trans_eq h
  calc
    _ ≤ ∫ ω in e, t * Real.exp (F ω) + t⁻¹ ∂μ :=
      integral_mono (hf.sup (integrable_const (0:ℝ))).restrict
        ((hi.restrict.const_mul t).add (integrable_const _)) (fun ω => tangent _ _ ht)
    _ = t * (∫ ω in e, Real.exp (F ω) ∂μ) + μ.real e * t⁻¹ := by
      rw [integral_add (hi.restrict.const_mul t) (integrable_const _),
        integral_const_mul,setIntegral_const,smul_eq_mul]
    _ ≤ t * 1 + t^2 * t⁻¹ := by
      rw [hm]
      exact add_le_add (mul_le_mul_of_nonneg_left hp ht.le) le_rfl
    _ = 2 * t := by field_simp; ring

end Tame

/-- A small mean makes the positive part small. -/
theorem positive_part (hf : Integrable F μ) (hi : Integrable (fun ω => Real.exp (-F ω)) μ)
    (h : (∫ ω, Real.exp (-F ω) ∂μ) = 1) (hε : 0 < ε) (hε' : ε ≤ 1) (hF : (∫ ω, F ω ∂μ) ≤ ε) :
    (∫ ω, max (F ω) 0 ∂μ) ≤ 3 * √ε := by
  let c := √ε
  have hc : 0 < c := Real.sqrt_pos.mpr hε
  have hs : ε = c^2 := (Real.sq_sqrt hε.le).symm
  have hc' : c ≤ 1 := Real.sqrt_le_one.mpr hε'
  have hp (s : ℝ) : max s 0 ≤ (Real.exp s - 1 - s)/c + c/2 := by
    rw [div_add' _ _ _ hc.ne',le_div_iff₀ hc]
    have h₁ := Real.add_one_le_exp s
    rcases le_total s 0 with h0|h0
    · rw [max_eq_right h0]
      nlinarith
    rw [max_eq_left h0]
    have h₂ := Real.quadratic_le_exp_of_nonneg h0
    nlinarith [sq_nonneg (s-c)]
  have ha (ω) : max (F ω) 0 ≤ F ω + ((Real.exp (-F ω) - 1 + F ω)/c + c/2) := by
    have h₁ := hp (-F ω)
    have h₂ : max (F ω) 0 = F ω + max (-F ω) 0 := by
      rcases le_total (F ω) 0 with h|h
      · rw [max_eq_right h,max_eq_left (by linarith)]; ring
      rw [max_eq_left h,max_eq_right (by linarith)]; ring
    rw [h₂]
    rw [sub_neg_eq_add] at h₁
    linarith
  have hj : Integrable (fun ω => (Real.exp (-F ω) - 1 + F ω)/c + c/2) μ :=
    (((hi.sub (integrable_const _)).add hf).div_const _).add (integrable_const _)
  refine (integral_mono (hf.sup (integrable_const (0:ℝ))) (hf.add hj) ha).trans ?_
  have he : (∫ ω, F ω + ((Real.exp (-F ω) - 1 + F ω)/c + c/2) ∂μ) =
      (∫ ω, F ω ∂μ) + ((∫ ω, F ω ∂μ)/c + c/2) := by
    have h₁ : Integrable (fun ω => Real.exp (-F ω) - 1) μ := hi.sub (integrable_const _)
    have h₂ : Integrable (fun ω => Real.exp (-F ω) - 1 + F ω) μ := h₁.add hf
    have h₃ : Integrable (fun ω => (Real.exp (-F ω) - 1 + F ω)/c) μ := h₂.div_const c
    rw [integral_add hf hj,integral_add h₃ (integrable_const _),integral_div,integral_add h₁ hf,
      integral_sub hi (integrable_const _),h]
    simp
  change (∫ ω, F ω + ((Real.exp (-F ω) - 1 + F ω)/c + c/2) ∂μ) ≤ 3 * c
  rw [he]
  have h₁ : (∫ ω, F ω ∂μ)/c ≤ c := by
    rw [div_le_iff₀ hc]
    nlinarith
  nlinarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
