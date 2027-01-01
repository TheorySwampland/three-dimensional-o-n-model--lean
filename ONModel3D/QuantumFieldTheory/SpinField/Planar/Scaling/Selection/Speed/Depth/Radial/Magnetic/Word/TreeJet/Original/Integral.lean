module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Observation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The shared-letter integral is computed with the exact finite
cylinder law. Recenterings preserve the original spin integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Report (Reads Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)

namespace Kernel

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem obs_integral (ν : ProbabilityMeasure Ω) (i : I) :
    (∫ σ, Y.obs P i σ ∂ν.toMeasure) =
      Meet.Mixing.mean ((reader P).draw ν) S (fun y => Y.prob y i) :=
  Meet.Mixing.Private.integral _ _ _ _

theorem value_integral (ν : ProbabilityMeasure Ω) (f : I → ℝ) :
    (∫ σ, Y.value P f σ ∂ν.toMeasure) =
      Meet.Mixing.mean ((reader P).draw ν) S (fun y => ∑ i, Y.prob y i * f i) := by
  rw [value_eq]
  exact Meet.Mixing.Private.integral _ _ _ _

theorem value_shift (hν : IsFreeBoundaryState betaChi ν) (z : Site) (f : I → ℝ) :
    (∫ σ, Y.value P f (StatisticalMechanics.shift z σ) ∂ν.toMeasure) =
      Meet.Mixing.mean ((reader P).draw ν) S (fun y => ∑ i, Y.prob y i * f i) := by
  have hv : MeasurePreserving (StatisticalMechanics.shift z) ν.toMeasure ν.toMeasure :=
    (Threshold.state_of_free hν).stationary _
  rw [← integral_map hv.aemeasurable (Y.value_measurable P f).aestronglyMeasurable,hv.map_eq]
  exact Y.value_integral P ν f

end Kernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
