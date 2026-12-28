module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Setting
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
import Mathlib.Tactic.Linarith

/-! Transfer the original window budget directly to the likelihood
increment of a fresh wall in the actual mixed history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

open scoped Real

private theorem event_log {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (h : Integrable f μ)
    (he : (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) = 1) (E : Set Ω) :
    (∫ x in E, f x ∂μ) ≤ 2 * √(μ.real E) := by
  let g := fun x => Real.exp (f x / 2)
  have hg : AEStronglyMeasurable g μ := (h.aemeasurable.div_const 2).exp.aestronglyMeasurable
  have hsq (x) : g x ^ 2 = Real.exp (f x) := by
    rw [show g x = Real.exp (f x / 2) from rfl, Real.exp_half, Real.sq_sqrt (Real.exp_pos _).le]
  have h₀ : 0 ≤ᵐ[μ] (fun x => g x ^ 2) := ae_of_all _ fun _ => sq_nonneg _
  have hi : Integrable (fun x => g x ^ 2) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable (f := fun x => g x ^ 2) (hg.pow 2) h₀).mp
    simp only [hsq, he]
    exact ENNReal.one_ne_top
  have hm : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg).mpr hi
  have hu : (∫ x, g x ^ 2 ∂μ) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae h₀ hi.aestronglyMeasurable]
    simp only [hsq, he, ENNReal.toReal_one]
  have hx : MemLp (fun _ : Ω => (1 : ℝ)) 2 (μ.restrict E) := memLp_const _
  have ht := Stiffness.Compact.integral_mul_le hx (hm.restrict E)
  have hgs (x) : 0 ≤ g x := (Real.exp_pos _).le
  simp only [one_mul, abs_of_nonneg (hgs _), one_pow, integral_const, smul_eq_mul,
    mul_one, measureReal_restrict_apply_univ] at ht
  have hs := (setIntegral_le_integral (s := E) hi h₀).trans_eq hu
  have hv : (∫ x in E, g x ∂μ) ≤ √(μ.real E) :=
    ht.trans (mul_le_of_le_one_right (by positivity)
      (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs))
  have hl : Integrable g (μ.restrict E) := (hm.integrable (by norm_num)).restrict
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2))
  rw [← integral_const_mul]
  apply integral_mono h.restrict (hl.const_mul _)
  intro x
  change f x ≤ 2 * Real.exp (f x / 2)
  linarith only [Real.add_one_le_exp (f x / 2)]

namespace Setting

variable (s : Setting ν U J P W L Z D A) {C : ℝ}
include s

/-- The wall density incurs the original event cost plus the universal
cost of a likelihood ratio with exponential moment one. -/
theorem event (X : ℝ) (hc : 0 ≤ C)
    (h : ∀ B : Set Channel.Field, (∫ σ in B, max (increment ν J P W σ) 0
        ∂ν.toMeasure) ≤ C * √(ν.toMeasure.real B)) (E : Set Sample) :
    (∫ p in E, gain ν X U L P Z D A p ∂Magnetic.law ν X A) ≤
      (C + 2) * √((Magnetic.law ν X A).real E) := by
  have hp : MeasurePreserving (fun p : Sample => p.1.1) (Magnetic.law ν X A) ν.toMeasure :=
    (White.spin_law X ν).comp (Magnetic.marginal ν X A)
  have hi : Integrable (increment ν J P W) ν.toMeasure :=
    (info_int ν (J ∪ P) W).sub (info_int ν J W)
  have hj : Integrable (fun p : Sample => increment ν J P W p.1.1) (Magnetic.law ν X A) :=
    hp.integrable_comp_of_integrable hi
  have hk := gain_integrable ν X U L P Z D A
  have hsub : Integrable (fun p => gain ν X U L P Z D A p - increment ν J P W p.1.1)
      (Magnetic.law ν X A) := hk.sub hj
  have he := event_log hsub (s.exponential X) E
  rw [integral_sub hk.restrict hj.restrict] at he
  linarith only [he, increment_event hp hc h E]

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
