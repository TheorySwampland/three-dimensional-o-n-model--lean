module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Measured
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Reference
import Mathlib.Tactic.Ring

/-! Projection identity for a real spin observable under Gaussian
reports. The comparison rule may use a different prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Filter Finset
open Stress.Fixed.Construction.Posterior.Precision
open scoped Topology


open StatisticalMechanics.FixedCenter.Five
open ProbabilityTheory

variable {Ω K E : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [OpensMeasurableSpace Ω] [Fintype K] [MeasurableSpace E]
    {S : K → Ω → ℝ} {X : Ω → ℝ}

def square (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (X : Ω → ℝ)
    (p : Sample Ω K) := (X p.1 - mean μ S X p) ^ 2

def gain (μ ρ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (X : Ω → ℝ) :=
  ∫ p, (mean ρ S X p - mean μ S X p) ^ 2 ∂ρ.toMeasure.prod (Heat.noise K)

variable (μ ρ : ProbabilityMeasure Ω)

theorem square_integrable (hs : ∀ i, Continuous (S i)) (hx : Continuous X) :
    Integrable (square μ S X) (ρ.toMeasure.prod (Heat.noise K)) := by
  obtain ⟨D, hd⟩ := compact_bound hx
  have hm (i) := (hs i).measurable
  unfold square
  exact Integrable.of_bound (((hx.measurable.comp measurable_fst).sub
    (measurable_mean μ hm hx.measurable)).pow_const 2).aestronglyMeasurable ((D+D)^2)
    (.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_pow]
      have hp := post_probability μ hm (report S p)
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
        (hd p.1) (abs_mean (post μ S (report S p)) hd))) _)


theorem projection (hs : ∀ i, Continuous (S i)) (hx : Continuous X) :
    (∫ p, square μ S X p ∂ρ.toMeasure.prod (Heat.noise K)) = risk ρ S X + gain μ ρ S X := by
  let a := fun y => ∫ ω, X ω ∂post μ S y
  have hm (i) := (hs i).measurable
  have ha : Measurable a :=
    measurable_post_mean μ hm measurable_id (F := fun _ => X) (hx.measurable.comp measurable_snd)
  let f := fun p : Ω × (K → ℝ) => (X p.1 - a p.2)^2
  have hf : Measurable f := ((hx.measurable.comp measurable_fst).sub
    (ha.comp measurable_snd)).pow_const _
  let G := fun y => ∫ ω, f (ω,y) ∂post ρ S y
  have hg : Measurable G :=
    measurable_post_mean ρ hm measurable_id (F := fun y ω => f (ω,y))
      (hf.comp measurable_swap)
  have he := Heat.integral_read_eq_integral_post (μ := ρ.toMeasure)
    (measurable_signal hm) zero_lt_one hf (square_integrable μ ρ hs hx)
  have hp := integral_map (μ := ρ.toMeasure.prod (Heat.noise K))
    (measurable_report hm).aemeasurable hg.aestronglyMeasurable
  have his : Integrable (fun p => (mean ρ S X p - mean μ S X p) ^ 2)
      (ρ.toMeasure.prod (Heat.noise K)) := by
    obtain ⟨D, hd⟩ := compact_bound hx
    apply Integrable.of_bound (((measurable_mean ρ hm hx.measurable).sub
      (measurable_mean μ hm hx.measurable)).pow_const 2).aestronglyMeasurable ((D+D)^2)
    apply ae_of_all
    intro p

    have h₁ := post_probability ρ hm (report S p)
    have h₂ := post_probability μ hm (report S p)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
      (abs_mean (post ρ S (report S p)) hd) (abs_mean (post μ S (report S p)) hd))) _
  refine (he.trans hp).trans ?_
  rw [risk, gain, ← integral_add (integrable_cov ρ hs hx hx) his]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hpost := post_probability ρ hm (report S p)
  have hsq := square_shift (P := post ρ S (report S p))
    (hx.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hx.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) (a (report S p))
  change (∫ ω, (X ω - a (report S p)) ^ 2 ∂post ρ S (report S p)) = _
  rw [hsq]
  have heq : (fun x => X x ^ 2) = X * X := funext fun _ => sq _
  rw [heq]
  change mean ρ S (X * X) p - 2 * mean μ S X p * mean ρ S X p + mean μ S X p ^ 2 =
    cov ρ S X X p + (mean ρ S X p - mean μ S X p)^2
  rw [cov]
  ring


omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
theorem measurable_risk (P : E → ProbabilityMeasure Ω)
    (hP : Measurable fun e => (P e).toMeasure) {W : E → K → Ω → ℝ}
    (hW : ∀ i, Measurable fun z : E × Ω => W z.1 i z.2) (hx : Measurable X) :
    Measurable fun e => risk (P e) (W e) X := by
  let κ : Kernel E Ω := ⟨fun e => (P e).toMeasure, hP⟩
  have hk : IsMarkovKernel κ := ⟨fun e => (P e).property⟩
  have h := measurable_mean_family P hP hW (X := fun _ => X) (hx.comp measurable_snd)
  have h' := measurable_mean_family P hP hW (X := fun _ => X * X)
    ((hx.mul hx).comp measurable_snd)
  have hc : Measurable (fun z : E × Sample Ω K => cov (P z.1) (W z.1) X X z.2) :=
    h'.sub (h.mul h)
  have hm := (hc.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.prod (Kernel.const E (Heat.noise K)))).measurable
  simp only [Kernel.prod_apply, Kernel.const_apply] at hm
  exact hm

omit [CompactSpace Ω] in
theorem risk_bound {D : ℝ} (h : ∀ x, |X x| ≤ D) (hs : ∀ i, Continuous (S i)) :
    ‖risk μ S X‖ ≤ 2 * (D * D) := by
  rw [Real.norm_eq_abs]
  unfold risk
  apply abs_mean
  intro p
  have hp := post_probability μ (fun i => (hs i).measurable) (report S p)
  exact abs_covariance (post μ S (report S p)) h h


variable (π : ProbabilityMeasure E) (P : E → ProbabilityMeasure Ω)
  (hP : Measurable fun e => (P e).toMeasure)

include hP in
theorem risk_integrable (hs : ∀ i, Continuous (S i)) (hx : Continuous X) :
    Integrable (fun e => risk (P e) S X) π.toMeasure := by
  obtain ⟨D, hd⟩ := compact_bound hx
  have hm := measurable_risk P hP (W := fun _ => S)
    (fun i => (hs i).measurable.comp measurable_snd) hx.measurable
  exact Integrable.of_bound hm.aestronglyMeasurable (2 * (D * D))
    (ae_of_all _ fun e => risk_bound (P e) hd hs)

include hP in
theorem integral_gain (hs : ∀ i, Continuous (S i)) (hx : Continuous X)
    (hm : μ.toMeasure = (⟨fun e => (P e).toMeasure, hP⟩ : Kernel E Ω) ∘ₘ π.toMeasure) :
    (∫ e, gain μ (P e) S X ∂π.toMeasure) =
      risk μ S X - ∫ e, risk (P e) S X ∂π.toMeasure := by
  let κ : Kernel E Ω := ⟨fun e => (P e).toMeasure, hP⟩
  have hk : IsMarkovKernel κ := ⟨fun e => (P e).property⟩
  let f (x : Ω) := ∫ w, square μ S X (x,w) ∂Heat.noise K

  have he (ν : ProbabilityMeasure Ω) :
      (∫ x, f x ∂ν.toMeasure) = risk ν S X + gain μ ν S X :=
    (integral_prod _ (square_integrable μ ν hs hx)).symm.trans (projection μ ν hs hx)
  have h0 := he μ
  rw [show gain μ μ S X = 0 by simp [gain], add_zero] at h0
  have hi : Integrable f μ.toMeasure := (square_integrable μ μ hs hx).integral_prod_left
  have he' : μ.toMeasure = (κ ∘ₖ Kernel.const Unit π.toMeasure) () :=
    hm.trans Measure.comp_eq_comp_const_apply
  rw [he'] at hi h0
  rw [Kernel.integral_comp hi, Kernel.const_apply] at h0
  have hu : Integrable (fun e => ∫ x, f x ∂(P e).toMeasure) π.toMeasure := hi.integral_comp
  change (∫ e, ∫ x, f x ∂(P e).toMeasure ∂π.toMeasure) = risk μ S X at h0
  rw [← h0, ← integral_sub hu (risk_integrable π P hP hs hx)]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (he (P e)).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
