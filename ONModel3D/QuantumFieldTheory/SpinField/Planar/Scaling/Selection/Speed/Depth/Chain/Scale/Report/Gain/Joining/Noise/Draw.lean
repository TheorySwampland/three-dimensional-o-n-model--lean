module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Sensor
import Mathlib.Probability.Moments.Variance

/-! At every resolution the private draw has exactly the original
letter law. Conditional means and independence are computed on
the full product of the private letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise

open Critical MeasureTheory Filter Reference
open UniqueCFT.Report (Law)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {h : ℝ} {n : ℕ}

open ProbabilityTheory
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {Ω : Type} [MeasurableSpace Ω] {U : Sensor Ω A} {ω : Ω}

theorem mapped (hc : Stress.ConformalLaw μ h) (n : ℕ) (W : Reader A) :
    (fine h n W).draw μ = W.sensor.draw μ := by
  have hd := Letter.Packet.Sensor.preserving hc n
  apply Subtype.ext
  change μ.toMeasure.bind (fun ω => W.sensor.given (D h n ω)) = μ.toMeasure.bind W.sensor.given
  rw [← Measure.bind_map hd.measurable.aemeasurable W.sensor.measurable_given.aemeasurable,
    hd.map_eq]

theorem given_mean (U : Sensor Ω A) (ω : Ω) (i : Site) (f : A → ℝ) :
    (∫ y, f (y i) ∂U.given ω) = (U.read ω i).mean f := by
  have hi (j : Site) : IsProbabilityMeasure (finiteLaw (U.read ω j).mass) :=
    finiteLaw_probability (fun a => ((U.read ω j).positive a).le) (U.read ω j).total
  have he : MeasurePreserving (fun y : Site → A => y i) (U.given ω)
      (finiteLaw (U.read ω i).mass) :=
    measurePreserving_eval_infinitePi (fun j => finiteLaw (U.read ω j).mass) i
  rw [← integral_map he.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    he.map_eq,integral_finiteLaw (fun a => ((U.read ω i).positive a).le)]
  rfl

omit [MeasurableSingletonClass A] in
theorem independent (U : Sensor Ω A) (ω : Ω) :
    iIndepFun (fun i (y : Site → A) => y i) (U.given ω) := by
  have hi (j : Site) : IsProbabilityMeasure (finiteLaw (U.read ω j).mass) :=
    finiteLaw_probability (fun a => ((U.read ω j).positive a).le) (U.read ω j).total
  exact iIndepFun_infinitePi (P := fun i => finiteLaw (U.read ω i).mass)
    (X := fun _ => id) (fun _ => measurable_id)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise
