module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Device

/-! Evaluate full-record and single-output fibers against an
arbitrary integrable test of the physical sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)

open MeasureTheory ProbabilityTheory Real
open Meet.Mixing (mean)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
open scoped ProbabilityTheory ENNReal

variable {Ω : Type} [MeasurableSpace Ω] (U : Sensor Ω A) (μ : ProbabilityMeasure Ω)

local notation "V" => sites K Y w
local notation "R" => Record Y w A

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem outcome_event {F : Ω → ℝ} (hF : Integrable F μ.toMeasure) (S : Set R) :
    (∫ y in Prod.snd ⁻¹' S, F y.1 ∂outcome K Y w U μ) =
      ∫ x, (device K Y w U x).mean (S.indicator (fun _ => 1)) * F x ∂μ.toMeasure := by
  have hs : MeasurableSet (Prod.snd ⁻¹' S : Set (Ω × R)) :=
    measurable_snd (Set.Finite.measurableSet (Set.toFinite S))
  have hi := ((outcome_first K Y w U μ).integrable_comp_of_integrable hF).indicator hs
  refine (integral_indicator hs).symm.trans ((Measure.integral_compProd hi).trans ?_)
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (∫ v, (Prod.snd ⁻¹' S : Set (Ω × R)).indicator (F ∘ Prod.fst) (x,v)
    ∂finiteLaw (device K Y w U x).mass) = _
  rw [integral_finiteLaw (fun v => ((device K Y w U x).positive v).le)]
  change _ = (device K Y w U x).mean (S.indicator (fun _ => 1)) * F x
  rw [Law.mean,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S <;> simp [hv,Set.indicator]

theorem outcome_full (v : R) :
    (outcome K Y w U μ).real {y | y.2 = v} = mean (U.draw μ) V (joint K Y w v) := by
  have h := outcome_event K Y w U μ (integrable_const (1:ℝ)) {v}
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  refine h.trans ?_
  rw [← Meet.Mixing.Private.integral]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [Law.mean,Set.indicator,device]

theorem outcome_single (i : Index w) (z : Output Y w A i) {F : Ω → ℝ}
    (hF : Integrable F μ.toMeasure) :
    (∫ y in {y | y.2 i = z}, F y.1 ∂outcome K Y w U μ) =
      ∫ x, observe U V (singleDraw K Y w i z) x * F x ∂μ.toMeasure := by
  refine (outcome_event K Y w U μ hF {v | v i = z}).trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  apply congrArg (· * F x)
  have h := marginal K Y w U x i (({z} : Set (Output Y w A i)).indicator (fun _ => 1))
  simp only [Set.indicator,Set.mem_singleton_iff,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at h
  refine Eq.trans ?_ h
  exact congrArg (device K Y w U x).mean (funext fun v => by
    by_cases hv : v i = z <;> simp [Set.indicator,hv])

theorem outcome_mass (i : Index w) (z : Output Y w A i) :
    (outcome K Y w U μ).real {y | y.2 i = z} = mean (U.draw μ) V (singleDraw K Y w i z) := by
  have h := outcome_single K Y w U μ i z (integrable_const (1:ℝ))
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  simpa only [mul_one,Meet.Mixing.Private.integral] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
