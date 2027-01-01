module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Separate

/-! The exterior endpoint consists of the other true readings
and the private outputs of those same legs. -/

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

open UniqueCFT.Report (Reads)
variable (i : Index w)

variable [MeasurableSpace A]

def remainingKernel : Kernel Ω (Remaining Y w A i) where
  toFun x := finiteLaw (remainingLaw K Y w U i x).mass
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro t _
    simp only [finiteLaw, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul, tsum_fintype]
    refine Finset.measurable_sum _ fun v _ => Measurable.mul (Measurable.ennreal_ofReal ?_) measurable_const
    exact Finset.measurable_sum _ fun y _ =>
      (Meet.Mixing.Private.measurable U V y).mul measurable_const

instance remaining_markov : IsMarkovKernel (remainingKernel K Y w U i) :=
  ⟨fun x => finiteLaw_probability (fun v => ((remainingLaw K Y w U i x).positive v).le)
    (remainingLaw K Y w U i x).total⟩

variable (f : Index w → Ω → ℝ) (hf : ∀ j, Measurable (f j))

abbrev Beyond (Y : Signal.Mark → ℕ × Finset Site) (w : List Signal.Mark) (A : Type)
    (i : Index w) := (Other w i → ℝ) × Remaining Y w A i

def farther (x : Ω) (j : Other w i) := f j.val x

include hf in
theorem farther_measurable : Measurable (farther w i f) :=
  Measurable.of_eval fun j => hf j.val

def external (v : Ω × R) : Beyond Y w A i :=
  (farther w i f v.1,fun j => v.2 j.val)

omit [Fintype A] in
include hf in
theorem external_measurable : Measurable (external (A := A) Y w i f) :=
  ((farther_measurable w i f hf).comp measurable_fst).prodMk <|
    Measurable.of_eval fun j => (measurable_pi_apply j.val).comp measurable_snd

def externalKernel (hf : ∀ j, Measurable (f j)) : Kernel Ω (Beyond Y w A i) :=
  Kernel.deterministic (farther w i f) (farther_measurable w i f hf) ×ₖ
    remainingKernel K Y w U i

instance external_markov : IsMarkovKernel (externalKernel K Y w U i f hf) := by
  unfold externalKernel
  infer_instance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
