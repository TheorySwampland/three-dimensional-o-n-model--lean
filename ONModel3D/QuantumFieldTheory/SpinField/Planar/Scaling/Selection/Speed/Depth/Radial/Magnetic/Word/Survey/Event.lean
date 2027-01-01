module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Endpoint

/-! For each report of the selected leg, integrate the selected
likelihood against the complete endpoint event. Disjointness enters
only through the conditional factorization of the private draws. -/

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

theorem event_law (hd : ∀ j, j ≠ i →
    Disjoint (legRegion K Y (w.get i)) (legRegion K Y (w.get j)))
    {D : Set (ℝ × Z)} (hD : MeasurableSet D) (z : Output Y w A i) :
    (M).real (event Y w i f z D) =
      ∫ x, observe U V (singleDraw K Y w i z) x * ((X ×ₖ W) x).real D ∂μ.toMeasure := by
  have hs := measurable_event Y w i f hf hD z
  have ht := (integrable_const (μ := M) (1:ℝ)).indicator hs
  refine (integral_indicator_one hs).symm.trans ((Measure.integral_compProd ht).trans ?_)
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (∫ o, (event Y w i f z D).indicator (fun _ => (1:ℝ)) (x,o)
    ∂finiteLaw (device K Y w U x).mass) =
    observe U V (singleDraw K Y w i z) x * ((X ×ₖ W) x).real D
  rw [exterior_event K Y w U i f hf x hD,
    integral_finiteLaw (fun o => ((device K Y w U x).positive o).le),
    ← factor_mean K Y w U i hd]
  refine sum_congr rfl fun o _ => congrArg (_ * ·) ?_
  by_cases ho : o i = z <;> simp [event,Set.indicator,external,ho]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
