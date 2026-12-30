module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Expectations and moments of posterior means under the full letter
law, and elementary bounds for powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (region)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m n N : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ}
    {H : (Site → A) → Ω → ℝ}

/-- A function of the spins and letters of one central box of cells. -/
structure Centered (L m : ℕ) (H : (Site → A) → Ω → ℝ) : Prop extends Local m H where
  spins : ∀ w, DependsOn (H w) (region 0 L (box m) : Set Site)

theorem power_decay (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0:ℝ), ∀ x : ℝ, 0 ≤ x → (1+x)^j * exp (-(ε*x)) ≤ B * exp (-(ε/2*x)) := by
  refine ⟨j.factorial * exp (ε/2) / (ε/2)^j,by positivity,fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (ε/2*(1+x)) (by positivity) j
  rw [div_le_iff₀ (by positivity),mul_pow,mul_add,mul_one,Real.exp_add] at h
  have h₁ : (1+x)^j ≤ j.factorial * exp (ε/2) / (ε/2)^j * exp (ε/2*x) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem triple_power {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    (1+(a+b))^j ≤ 3^j * (1+(a^j+b^j)) := by
  have ha' : 0 ≤ a^j := pow_nonneg ha j
  have hb' : 0 ≤ b^j := pow_nonneg hb j
  let t := max 1 (max a b)
  have ht : 1+(a+b) ≤ 3*t := by
    have h₁ : (1:ℝ) ≤ t := le_max_left _ _
    have h₂ : a ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have h₃ : b ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [h₁,h₂,h₃]
  refine (pow_le_pow_left₀ (by positivity) ht j).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold t
  rcases max_choice 1 (max a b) with h | h
  · rw [h,one_pow]
    linarith only [ha',hb']
  · rw [h]
    rcases max_choice a b with h' | h' <;> rw [h'] <;> linarith only [ha',hb']

namespace Reported

variable (h : Reported ν p P κ δ)
include h

omit [Nonempty A] in
/-- The expectation under all letters of a posterior mean. -/
theorem expect {F : Word A n × Ω → ℝ} {B : ℝ} (hF : Test F B) :
    (∫ w, ∫ σ, F ((box n).restrict w,σ) ∂P.posterior ν n ((box n).restrict w) ∂p.toMeasure) =
      ∫ q, F ((box n).restrict q.2,q.1) ∂joint (reader P) ν := by
  rw [h.integral hF,Measure.integral_compProd (hF.integrable _),words]
  exact (integral_map (φ := (box n).restrict (π := fun _ => A))
    (f := fun y => ∫ σ, F (y,σ) ∂P.posterior ν n y) (Finset.measurable_restrict _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable).symm

theorem mean_moment (hH : Local n H) {k : ℕ} (hk : 0 < k) :
    (∫ w, |mean P ν n H ((box n).restrict w)|^k ∂p.toMeasure) ≤
      ∫ q, |lift H q|^k ∂joint (reader P) ν := by
  have hv := h.vector_moment hH hk
  have hl := Transport.localize_moment h.entries_pos (box n) (h.vector H) k hk
  rw [h.localize_vector hH,eLpNorm_congr_ae (Meet.Terminal.evaluate_word p (box n) _)] at hl
  have hm : Measurable (mean P ν n H ∘ (box n).restrict (π := fun _ => A)) :=
    (measurable_of_finite _).comp (Finset.measurable_restrict _)
  refine (lpNorm_power hm.aestronglyMeasurable hk).symm.trans_le (le_trans ?_ hv.2)
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hv.1.ne hl) k

end Reported

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
