module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The endpoint variation of the observation information is at most
the information of the spin record generating all the final signals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Filter Finset
open Stress.Fixed.Construction.Posterior.Precision
open scoped Topology


open ProbabilityTheory InformationTheory StatisticalMechanics.FixedCenter.Five
open scoped ENNReal

variable {Ω K E F : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [OpensMeasurableSpace Ω] [Fintype K] [MeasurableSpace E] [MeasurableSpace F]
    {S X : K → Ω → ℝ} {u v : K → ℝ}

variable (μ : ProbabilityMeasure Ω) (π : ProbabilityMeasure E)
    (P : E → ProbabilityMeasure Ω) (hp : Measurable fun e => (P e).toMeasure)
    (hX : ∀ i, Continuous (X i))

theorem score_mean (hs : ∀ i, Continuous (S i))
    (hm : μ.toMeasure = (⟨fun e => (P e).toMeasure, hp⟩ : Kernel E Ω) ∘ₘ π.toMeasure) :
    Integrable (fun e => score μ (P e) S) π.toMeasure ∧
      (∫ e, score μ (P e) S ∂π.toMeasure) = energy μ S := by
  let κ : Kernel E Ω := ⟨fun e => (P e).toMeasure, hp⟩
  have hk : IsMarkovKernel κ := ⟨fun e => (P e).property⟩
  let f (x : Ω) := ∫ w, logOutput μ S (x,w) ∂Heat.noise K
  have he (ρ : ProbabilityMeasure Ω) : score μ ρ S = ∫ x, f x ∂ρ.toMeasure :=
    integral_prod _ (cross_integrable μ ρ hs)
  have hi : Integrable f μ.toMeasure := (integrable_logOutput μ hs).integral_prod_left
  have he' : μ.toMeasure = (κ ∘ₖ Kernel.const Unit π.toMeasure) () :=
    hm.trans Measure.comp_eq_comp_const_apply

  change _ ∧ _ = score μ μ S
  simp_rw [he]
  rw [he'] at hi ⊢
  exact ⟨hi.integral_comp, (Kernel.integral_comp hi).symm⟩

def delta (μ ρ : ProbabilityMeasure Ω) (X : K → Ω → ℝ) (u v : K → ℝ) :=
  (energy ρ (curve X u v 1) - energy μ (curve X u v 1)) -
    (energy ρ (curve X u v 0) - energy μ (curve X u v 0))

include hp hX in
theorem delta_integrable (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Integrable (fun e => delta μ (P e) X u v) π.toMeasure := by
  have hi := (difference μ π P hp hX u v).integral_prod_right
  apply (hi.div_const 2).congr
  apply ae_of_all
  intro e
  have he := integrate_difference μ hX (P e) hu hv
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  exact (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr (he.trans (mul_comm _ _))

include hX in
theorem endpoint (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : μ.toMeasure = (⟨fun e => (P e).toMeasure, hp⟩ : Kernel E Ω) ∘ₘ π.toMeasure)
    {Z : Ω → F} (hz : Measurable Z)
    {W : F → K → ℝ} (hw : Measurable W)
    (he : ∀ x, signal (curve X u v 1) x = W (Z x)) :
    ENNReal.ofReal (increment μ π P X u v) ≤
      ∫⁻ e, klDiv ((P e).toMeasure.map Z) (μ.toMeasure.map Z) ∂π.toMeasure := by

  let S := curve X u v
  have hs (t i) : Continuous (S t i) := continuous_const.mul (hX i)
  let D := fun e => delta μ (P e) X u v
  let q := fun e => (score μ (P e) (S 1) - score μ (P e) (S 0)) -
    (energy μ (S 1) - energy μ (S 0))
  obtain ⟨h₀,e₀⟩ := score_mean μ π P hp (hs 0) hm
  obtain ⟨h₁,e₁⟩ := score_mean μ π P hp (hs 1) hm
  have hi : Integrable q π.toMeasure := (h₁.sub h₀).sub (integrable_const _)
  have hq : (∫ e, q e ∂π.toMeasure) = 0 := by
    have hj : Integrable (fun e => score μ (P e) (S 1) - score μ (P e) (S 0))
        π.toMeasure := h₁.sub h₀
    unfold q
    rw [integral_sub hj (integrable_const _), integral_sub h₁ h₀, e₁, e₀,
      integral_const, probReal_univ, one_smul, sub_self]
  have hd : Integrable D π.toMeasure := delta_integrable μ π P hp hX hu hv
  let f := fun e => max (D e - q e) 0
  have hf : Integrable f π.toMeasure := (hd.sub hi).sup (integrable_const _)
  have hb : increment μ π P X u v ≤ ∫ e, f e ∂π.toMeasure := by
    have hh := integral_mono (hd.sub hi) hf (fun e => le_max_left _ _)
    simp only [Pi.sub_apply] at hh
    rw [integral_sub hd hi, hq, sub_zero] at hh
    exact hh

  apply (ENNReal.ofReal_le_ofReal hb).trans
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => le_max_right _ _)]
  apply lintegral_mono
  intro e
  have hn (t) : 0 ≤ energy (P e) (S t) - score μ (P e) (S t) :=
    (output μ (P e) (hs t)) ▸ ENNReal.toReal_nonneg
  apply le_trans _ (bound μ (P e) (hs 1) hz hw he)
  apply ENNReal.ofReal_le_ofReal
  apply max_le _ (hn 1)
  change (energy (P e) (S 1) - energy μ (S 1) - (energy (P e) (S 0) - energy μ (S 0))) -
    (score μ (P e) (S 1) - score μ (P e) (S 0) - (energy μ (S 1) - energy μ (S 0))) ≤ _
  linarith only [hn 0]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
