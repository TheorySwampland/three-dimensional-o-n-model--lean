module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth.Realization.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression.Regular
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import Mathlib.Tactic.Linarith

/-! Along one moving-temperature realization, both normalizations
and all predictions use the original sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Length (input)
open QFTInfra.Foundation
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {η c C : ℝ}

theorem realization {D : Set (Point 2)}
    (hS : IsRawField S) (h : Reheat.Realization S b a z P) (hg : Reheat.Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (_hC : 0 < C) (hD : IsOpen D) :
    ∀ A Tests, Moving.Noisy (fun i => XY.freeState (b i)) D a A Tests →
      Moving.Finite D (fun i => XY.freeState (b i)) S z a A Tests := by
  intro A Tests hn
  have ha := Ratio.tendsto_atBot_of_vanishing h.fine
  have ht (i) : Length.Return.Active (XY.freeState (b i)) :=
    Length.Return.Active.band (b i)
  have hh := Compression.history (β := fun i => (b i).val) hg hc (fun i => (b i).property) h.mass
  obtain ⟨R,B,hR,hB,hu⟩ := units h hg hη hc
  have hL := inv_pos.mpr hc
  refine finite hS ha h.field.1
    (net_of_bound hD (fun i => input (b i)) hS ha (by linarith : 1 ≤ 3/2+η) hL hh
      hR (hu.mono fun _ hi => hi.1)) ?_
  exact Compression.of_regular ht h.fine hη hL hh hB (hu.mono fun _ hi => hi.2) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth
end
