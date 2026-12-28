module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Tangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The comparison likelihood has mean one under unshifted noise.
Bayes' formula transports its positive log square into the conditional
calculation at the actual observed output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics.FixedCenter.Five
open Stress.Fixed.Construction.Posterior.Precision
open scoped ENNReal

section

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    (μ : ProbabilityMeasure Ω) {S : K → Ω → ℝ}

theorem ratio_noise (hs : ∀ j, Measurable (S j)) :
    (∫ y, ratioAt μ S y ∂Heat.noise K) = 1 := by
  have hn : Heat.noise K = volume.withDensity
      (fun z => ENNReal.ofReal (Heat.pdf 1 0 z)) := by
    simpa using Heat.noise_density one_pos (0 : K → ℝ)
  have hm := (Heat.continuous_pdf (ι := K) 1).measurable.comp
    (show Measurable (fun y : K → ℝ => ((0:K → ℝ),y)) from
      measurable_const.prodMk measurable_id)
  have hm' : Measurable (fun y : K → ℝ => Heat.pdf 1 0 y) := hm
  have h := measurable_signal hs
  let := Heat.probability_observed μ.toMeasure h 1
  have he := Bridge.Joined.output_integral μ.toMeasure h (fun _ => 1)
  simp only [one_mul, integral_const,probReal_univ,one_smul] at he
  refine Eq.trans ?_ he.symm
  rw [hn, integral_withDensity_eq_integral_toReal_smul hm'.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [ENNReal.toReal_ofReal (Heat.pdf_pos one_pos _ _).le, smul_eq_mul, ratioAt,
    mul_div_cancel₀ _ (Heat.pdf_pos one_pos _ _).ne']

theorem plus_noise (hs : ∀ j, Measurable (S j)) :
    Integrable (fun y => plus μ S y ^ 2) (Heat.noise K) ∧
      (∫ y, plus μ S y ^ 2 ∂Heat.noise K) ≤ 4 := by
  have hi : Integrable (ratioAt μ S) (Heat.noise K) := by
    by_contra h
    have he := ratio_noise μ hs
    rw [integral_undef h] at he
    exact zero_ne_one he
  have ht (y) : plus μ S y ^ 2 ≤ 4 * ratioAt μ S y := by
    have hp := ratioAt_pos μ hs y
    have hd := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    rw [Real.log_sqrt hp.le] at hd
    have he : plus μ S y ≤ 2 * Real.sqrt (ratioAt μ S y) :=
      max_le (by linarith) (by positivity)
    refine (pow_le_pow_left₀ (le_max_right _ _) he 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hp.le]
    ring
  have hu : Integrable (fun y => plus μ S y ^ 2) (Heat.noise K) :=
    (hi.const_mul 4).mono' ((plus_cont μ hs).pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (ht y))
  refine ⟨hu, (integral_mono hu (hi.const_mul 4) ht).trans_eq ?_⟩
  rw [integral_const_mul, ratio_noise μ hs, mul_one]

def remainder (S : K → Ω → ℝ) (y : K → ℝ) :=
  ∫ x, plus μ S (y - signal S x)^2 ∂post μ S y

theorem remainder_le (hs : ∀ j, Measurable (S j)) :
    Integrable (remainder μ S) (Heat.observed μ.toMeasure (signal S) 1) ∧
      (∫ y, remainder μ S y ∂Heat.observed μ.toMeasure (signal S) 1) ≤ 4 := by
  let F := fun p : Sample Ω K => plus μ S (p.2 - signal S p.1)^2
  have hf : Measurable F :=
    ((plus_cont μ hs).measurable.comp
      (measurable_snd.sub ((measurable_signal hs).comp measurable_fst))).pow_const _
  have he (p : Sample Ω K) : F (p.1, Heat.read (signal S) 1 p) = plus μ S p.2 ^ 2 := by
    simp only [F,Heat.read,one_smul,add_sub_cancel_left]
  obtain ⟨hi,hh⟩ := plus_noise μ hs
  have hu : Integrable (fun p => F (p.1, Heat.read (signal S) 1 p))
      (μ.toMeasure.prod (Heat.noise K)) := by
    simp_rw [he]
    exact hi.comp_snd _
  refine ⟨Heat.integrable_integral_post (measurable_signal hs) one_pos hf hu, ?_⟩
  have ht := Heat.integral_read_eq_integral_post (measurable_signal hs) one_pos hf hu
  simp_rw [he] at ht
  rw [integral_fun_snd (fun y => plus μ S y ^ 2), probReal_univ, one_smul] at ht
  exact ht.symm.trans_le hh

end

def tail (t x : ℝ) := 4*t*max (x-t) 0

theorem tail_le {t : ℝ} (ht : 0 < t) (x : ℝ) : tail t x ≤ max x 0 ^ 2 := by
  unfold tail
  rcases le_or_gt x t with hx|hx
  · rw [max_eq_right (sub_nonpos.mpr hx),mul_zero]
    exact sq_nonneg _
  rw [max_eq_left (sub_nonneg.mpr hx.le), max_eq_left (ht.trans hx).le]
  linarith only [sq_nonneg (x - 2*t)]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {b : ℝ}

theorem tail_integrable (hi : Integrable f μ) (t : ℝ) :
    Integrable (fun x => tail t (f x)) μ :=
  (((hi.sub (integrable_const t)).sup (integrable_const 0)).const_mul (4*t))

theorem tail_event (hi : Integrable f μ) (hb : 0 < b)
    (h : ∀ t : ℝ, 0 < t → (∫ x, tail t (f x) ∂μ) ≤ b^2) (E : Set Ω) :
    (∫ x in E, max (f x) 0 ∂μ) ≤ b * Real.sqrt (μ.real E) := by
  rcases (measureReal_nonneg (μ := μ) (s := E)).eq_or_lt with he|he
  · have hz := (measureReal_eq_zero_iff (measure_ne_top μ E)).mp he.symm
    simp [hz, measureReal_def]
  let t := b / (2 * Real.sqrt (μ.real E))
  have ht : 0 < t := by unfold t; positivity
  let g (x : Ω) := max (f x-t) 0
  have hg : Integrable g μ := (hi.sub (integrable_const _)).sup (integrable_const _)
  have hk : (∫ x, g x ∂μ) ≤ b^2 / (4*t) := by
    rw [le_div_iff₀ (by positivity), mul_comm, ← integral_const_mul]
    exact h t ht
  have h₀ : Integrable (fun x => max (f x) 0) μ := hi.sup (integrable_const _)
  calc
    _ ≤ ∫ x in E, t + g x ∂μ := by
      apply integral_mono h₀.restrict ((integrable_const _).add hg.restrict)
      intro x
      exact max_le (sub_le_iff_le_add'.mp (le_max_left _ _))
        (add_nonneg ht.le (le_max_right _ _))
    _ ≤ μ.real E * t + b^2 / (4*t) := by
      rw [integral_add (integrable_const _) hg.restrict, setIntegral_const, smul_eq_mul]
      exact add_le_add le_rfl
        ((setIntegral_le_integral hg (ae_of_all _ fun _ => le_max_right _ _)).trans hk)
    _ = _ := by
      have hr := Real.sqrt_pos.mpr he
      unfold t
      field_simp
      rw [Real.sq_sqrt he.le]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
