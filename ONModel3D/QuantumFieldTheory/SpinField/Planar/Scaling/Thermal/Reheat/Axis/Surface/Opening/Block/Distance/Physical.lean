module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth.Realization.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth.Net
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import Mathlib.Tactic.Linarith

/-! Apply the thermal growth estimates in both directions, using the
same physical normalization for the sample and the limiting record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance

open Planar.Recovery
open Recovery.Block (Generates Contains)
open Critical MeasureTheory Filter NonGaussian QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {t : ℕ → Length.Band} {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    {D : Set (Point 2)} {A B : ℕ → Set Site} {b : ℕ → Cut}

theorem of_noisy (hS : IsRawField S) (h : Reheat.Realization S t a z μ)
    (hD : IsOpen D) (hA : Contains D a A) (hb : Generates D μ b)
    (hs : Infrared.Moving.Noisy (fun i => XY.freeState (t i)) D a A (Recovery.Block.Distance.Tests B)) :
    One A B (fun i => XY.freeState (t i)) S z a b := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Length.Remote.growth Current.bounded_twist
  have ha := Ratio.tendsto_atBot_of_vanishing h.fine
  have ht (i) := Length.Return.Active.band (t i)
  have hh := Infrared.Compression.history (β := fun i => (t i).val) hg hc
    (fun i => (t i).property) h.mass
  obtain ⟨R,L,hR,hL,hu⟩ := Infrared.Smooth.units h hg hη hc
  have hn := Infrared.Smooth.net_of_bound hD (fun i => Length.input (t i)) hS ha
    (by linarith : 1 ≤ 3/2+η) (inv_pos.mpr hc) hh hR (hu.mono fun _ hi => hi.1)
  have hp := Infrared.Compression.of_regular ht h.fine hη (inv_pos.mpr hc) hh hL
    (hu.mono fun _ hi => hi.2) hs
  have hy (i Y) (hy : Recovery.Block.Distance.Tests B i Y) := And.intro hy.1 hy.2.1
  intro d hd
  filter_upwards [Block.Prediction.uniform hS h.field.1 hb hn hp hA hy hd] with j hj
  filter_upwards [hj] with i hi Y hY hY' hB
  exact hi Y ⟨hY,hY',hB⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance
