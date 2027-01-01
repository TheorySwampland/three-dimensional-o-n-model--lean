module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Pair.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Response
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Locate an unscaled tag in the common stationary reader. Its band stays a fixed fraction of the separation inside the reporting annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {A : Type} [Fintype A] {m g : ℕ}

def scale (m g : ℕ) (a : Signal.Mark) : ℝ :=
  (a.2.1 : ℝ) / (64 * g * width m)

def center (a : Signal.Mark) : Point 2 := embed a.1

def read (W : Reader (A × Tag.Bits)) (a : Signal.Mark) (ω : Field 2) :=
  (W.sensor.read ω a.1).mean (Tag.mark a.2.2)

def surface (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (m g : ℕ) (a : Signal.Mark) :=
  μ.toMeasure[read W a | info (band (center a) (scale m g a))]

variable (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (m g : ℕ) (a : Signal.Mark)

theorem read_le (ω : Field 2) : |read W a ω| ≤ 1 :=
  UniqueCFT.Report.Law.abs_mean_bound _ fun _ => (Tag.abs_mark ..).le

theorem surface_measurable :
    Measurable[info (band (center a) (scale m g a))] (surface μ W m g a) :=
  stronglyMeasurable_condExp.measurable

theorem surface_le : ∀ᵐ ω ∂μ.toMeasure, |surface μ W m g a ω| ≤ 1 := by
  simp only [surface,← Real.norm_eq_abs]
  exact ae_bdd_norm_condExp_of_ae_bdd_norm
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (read_le W a ω))

theorem surface_integrable : Integrable (surface μ W m g a) μ.toMeasure :=
  integrable_condExp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
