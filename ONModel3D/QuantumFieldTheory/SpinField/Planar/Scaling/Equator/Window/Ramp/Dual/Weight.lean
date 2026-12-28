module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Table
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Likelihoods of a finite list of raw Gaussian observations.
The hidden spins can be marginalized in any finite containing window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual

open LayerBridge.Exterior (read continuous_read)
open scoped ENNReal

def labels (J : Finset Site) (D : Finset Tag) : Finset Label :=
  truth J ∪ D.image Sum.inr

/-- Agreement on the exact sites and on the listed Gaussian entries. -/
def On {E : Type*} (J : Finset Site) (D : Finset Tag) (f : Sample → E) : Prop :=
  ∀ x y, (∀ i ∈ J, x.1 i = y.1 i) → (∀ j ∈ D, x.2 j = y.2 j) → f x = f y

def weight (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Tag) (p : Sample) : ℝ :=
  Budget.actual ν U p.1 * Real.exp (∑ j ∈ D, entry X j p)

def fill (B : Finset Site) (p : Sample × Pattern 2 B) : Sample :=
  (fillRegion B p.1.1 p.2, p.1.2)

/-- Density on the specified coordinates against independent
reference spins and standard, unshifted Gaussian entries. -/
def density (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset Tag) (p : Sample) : ℝ :=
  ∫ η, weight ν X U D (fill (U \ J) (p, η)) ∂reference 2 (U \ J)

variable {U J : Finset Site} {D : Finset Tag} {ν : Channel.State} {X : ℝ} {j : Tag}

theorem on_iff {f : Sample → ℝ} : On J D f ↔ Uses same (labels J D) f := by
  constructor
  · intro h x y he
    apply h x y
    · intro i hi
      exact he _ (mem_union_left _ ((mem_truth _ _).mpr hi))
    · intro k hk
      exact he _ (mem_union_right _ (mem_image_of_mem _ hk))
  · intro h x y ht hn
    apply h x y
    intro l hl
    rcases mem_union.mp hl with h₁|h₂
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h₁
      exact ht i hi
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h₂
      exact hn k hk

theorem entry_on {x y : Sample} (hi : x.1 j.1 = y.1 j.1) (hj : x.2 j = y.2 j) :
    entry X j x = entry X j y := by simp only [entry, signal, Channel.signal, hi, hj]

theorem weight_on (ν : Channel.State) (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ U) :
    On U D (weight ν X U D) := by
  intro x y ht hn
  have he : read U x.1 = read U y.1 := funext fun i => ht i i.property
  have hs : ∑ k ∈ D, entry X k x = ∑ k ∈ D, entry X k y := sum_congr rfl
    (fun k hk => entry_on (X := X) (ht _ (hd k hk)) (hn k hk))
  simp only [weight, Budget.actual, he, hs]

theorem weight_pos (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Tag) (p : Sample) :
    0 < weight ν X U D p :=
  mul_pos (Budget.positive ν U p.1) (Real.exp_pos _)

theorem continuous_entry (X : ℝ) (j : Tag) : Continuous (entry X j) := by
  have hs := continuous_signal X j
  unfold entry score
  fun_prop

theorem continuous_weight (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Tag) :
    Continuous (weight ν X U D) :=
  ((Budget.continuous_actual ν U).comp continuous_fst).mul
    (continuous_finsetSum _ (fun j _ => continuous_entry X j)).rexp

theorem measurable_weight (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Tag) :
    Measurable (weight ν X U D) :=
  ((Budget.continuous_actual ν U).measurable.comp measurable_fst).mul
    (Finset.measurable_fun_sum _ (fun j _ => measurable_entry X j)).exp

theorem measurable_fill (B : Finset Site) : Measurable (fill B) :=
  (((continuous_fillRegion B).measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst))

theorem measurable_density (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset Tag) :
    Measurable (density ν X U J D) :=
  (((measurable_weight ν X U D).comp (measurable_fill (U \ J))).stronglyMeasurable.integral_prod_right'
    (ν := reference 2 (U \ J))).measurable

theorem fiber_integrable (ν : Channel.State) (X : ℝ) (U B : Finset Site) (D : Finset Tag)
    (p : Sample) :
    Integrable (fun η => weight ν X U D (fill B (p, η))) (reference 2 B) := by
  have hf : Continuous fun η => fill B (p, η) :=
    (continuous_fill B p.1).prodMk (continuous_const (y := p.2))
  exact ((continuous_weight ν X U D).comp hf).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem density_on (ν : Channel.State) (X : ℝ) (J : Finset Site)
    (hd : ∀ j ∈ D, j.1 ∈ U) : On J D (density ν X U J D) := by
  intro x y ht hn
  refine integral_congr_ae (ae_of_all _ fun η => weight_on ν X hd _ _ ?_ hn)
  intro i hi
  by_cases h : i ∈ J
  · simp [fill, fillRegion, h, ht i h]
  · simp [fill, fillRegion, hi, h]

/-- Cost of bounding one log density term, uniform in all spin
variables. -/
def envelope (X : ℝ) (D : Finset Tag) (p : Sample) : ℝ :=
  ∑ j ∈ D, ∑ k : Fin 2,
    (Real.sqrt (j.2 / X) * |p.2 j k| + (Real.sqrt (j.2 / X)) ^ 2 / 2)

theorem envelope_bound (X : ℝ) (D : Finset Tag) (p : Sample) :
    |∑ j ∈ D, entry X j p| ≤ envelope X D p := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  unfold entry score
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have he : |signal X j p.1 k| ≤ Real.sqrt (j.2 / X) := by
    have h : |(p.1 j.1).val k| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ k).trans_eq (norm_eq_of_mem_sphere _)
    change |Real.sqrt (j.2 / X) * (p.1 j.1).val k| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (signal X j p.1 k) ^ 2 / 2)]
  exact add_le_add (mul_le_mul_of_nonneg_right he (abs_nonneg _))
    (div_le_div_of_nonneg_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2)
      (by norm_num))

theorem integrable_axis (ν : Channel.State) (X : ℝ) (j : Tag) (k : Fin 2) :
    Integrable (fun p : Sample => p.2 j k) (law ν X) := by
  have hm : Measurable (fun p : Sample => p.2 j k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_snd)
  apply ((preserving ν X).integrable_comp hm.aestronglyMeasurable).mp
  have hp := measurePreserving_eval_infinitePi (fun _ : Tag => Heat.noise (Fin 2)) j
  have ht : Integrable (fun z : Tag → Channel.Vector => z j k) noise :=
    hp.integrable_comp_of_integrable ((Heat.integrable_noise (Fin 2)).eval k)
  have hs : Continuous fun σ => signal X j σ k :=
    (continuous_apply k).comp (continuous_signal X j)
  exact ((hs.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)).comp_fst
    noise).add (ht.comp_snd ν.toMeasure)

theorem integrable_envelope (ν : Channel.State) (X : ℝ) (D : Finset Tag) :
    Integrable (envelope X D) (law ν X) :=
  integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    ((integrable_axis ν X j k).abs.const_mul _).add (integrable_const _)

theorem density_control (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset Tag) :
    ∃ K : ℝ, ∀ p, 0 < density ν X U J D p ∧
      |Real.log (density ν X U J D p)| ≤ K + envelope X D p := by
  have hc := (Budget.continuous_actual ν U).log (fun x => (Budget.positive ν U x).ne')
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K, fun p => ?_⟩
  let L := K + envelope X D p
  have he (η : Pattern 2 (U \ J)) :
      |Real.log (weight ν X U D (fill (U \ J) (p, η)))| ≤ L := by
    let w := fill (U \ J) (p, η)
    rw [weight, Real.log_mul (Budget.positive _ _ _).ne' (Real.exp_ne_zero _), Real.log_exp]
    have hk : |Real.log (Budget.actual ν U w.1)| ≤ K := by
      rw [← Real.norm_eq_abs]
      exact hK _ (Set.mem_univ _)
    exact (abs_add_le _ _).trans (add_le_add hk (envelope_bound X D w))
  have hm (η : Pattern 2 (U \ J)) : Real.exp (-L) ≤ weight ν X U D (fill (U \ J) (p, η)) ∧
      weight ν X U D (fill (U \ J) (p, η)) ≤ Real.exp L := by
    obtain ⟨hl, hr⟩ := abs_le.mp (he η)
    exact ⟨(Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log (weight_pos _ _ _ _ _)),
      (Real.exp_log (weight_pos _ _ _ _ _)).symm.trans_le (Real.exp_le_exp.mpr hr)⟩
  have hi := fiber_integrable ν X U (U \ J) D p
  have hl : Real.exp (-L) ≤ density ν X U J D p := by
    simpa only [integral_const, probReal_univ, one_smul, density] using
      integral_mono (integrable_const _) hi (fun η => (hm η).1)
  have hr : density ν X U J D p ≤ Real.exp L := by
    simpa only [integral_const, probReal_univ, one_smul, density] using
      integral_mono hi (integrable_const _) (fun η => (hm η).2)
  have hp := (Real.exp_pos _).trans_le hl
  exact ⟨hp, abs_le.mpr ⟨(Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hl),
    (Real.log_le_log hp hr).trans_eq (Real.log_exp _)⟩⟩

theorem density_pos (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset Tag) (p : Sample) :
    0 < density ν X U J D p := ((density_control ν X U J D).choose_spec p).1

theorem log_integrable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset Tag) :
    Integrable (fun p => Real.log (density ν X U J D p)) (law ν X) := by
  obtain ⟨K, hK⟩ := density_control ν X U J D
  exact ((integrable_const K).add (integrable_envelope ν X D)).mono'
    (measurable_density ν X U J D).log.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hK p).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White
end
