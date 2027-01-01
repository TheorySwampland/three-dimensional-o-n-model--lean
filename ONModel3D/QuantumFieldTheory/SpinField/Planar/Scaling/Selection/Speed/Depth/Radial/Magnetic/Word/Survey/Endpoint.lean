module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Exterior

/-! Evaluate the full exterior kernel at a sample and identify its
product with the inner point mass on arbitrary measurable tests. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    (f : Index w → Ω → ℝ) (hf : ∀ j, Measurable (f j))

local notation "M" => outcome K Y w U μ
local notation "Z" => Beyond Y w A i
local notation "X" => Kernel.deterministic (f i) (hf i)
local notation "W" => externalKernel K Y w U i f hf
local notation "B" => external Y w i f

theorem exterior_event (x : Ω) {D : Set (ℝ × Z)} (hD : MeasurableSet D) :
    ((X ×ₖ W) x).real D = (remainingLaw K Y w U i x).mean
      (fun t => D.indicator (fun _ => 1) (f i x,farther w i f x,t)) := by
  rw [externalKernel,Kernel.prod_apply,Kernel.prod_apply]
  change ((Measure.dirac (f i x)).prod ((Measure.dirac (farther w i f x)).prod
    (remainingKernel K Y w U i x))).real D = _
  have hm : Measurable (fun t : Z => D.indicator (1 : ℝ × Z → ℝ) (f i x,t)) :=
    (measurable_one.indicator hD).comp measurable_prodMk_left
  rw [Measure.dirac_prod,Measure.dirac_prod,
    ← integral_indicator_one hD,integral_map measurable_prodMk_left.aemeasurable
      (measurable_one.indicator hD).aestronglyMeasurable,
    integral_map measurable_prodMk_left.aemeasurable
      hm.aestronglyMeasurable]
  exact integral_finiteLaw (fun t => ((remainingLaw K Y w U i x).positive t).le)
    (fun t => D.indicator (fun _ => 1) (f i x,farther w i f x,t))

def selected (v : Ω × R) := v.2 i

def event (z : Output Y w A i) (D : Set (ℝ × Z)) :=
  {v : Ω × R | v.2 i = z ∧ (f i v.1,B v) ∈ D}

omit [Fintype A] [MeasurableSingletonClass A] in
theorem measurable_selected : Measurable (selected (Ω := Ω) (A := A) Y w i) :=
  (measurable_pi_apply i).comp measurable_snd

omit [Fintype A] in
include hf in
theorem measurable_event {D : Set (ℝ × Z)} (hD : MeasurableSet D) (z : Output Y w A i) :
    MeasurableSet (event Y w i f z D) :=
  (measurable_selected (Ω := Ω) Y w i (measurableSet_singleton z)).inter
    (((hf i).comp measurable_fst |>.prodMk (external_measurable (A := A) Y w i f hf)) hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
