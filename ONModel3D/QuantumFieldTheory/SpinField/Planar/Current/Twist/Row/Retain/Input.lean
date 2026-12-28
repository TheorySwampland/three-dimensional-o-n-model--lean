module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Record.Speed

/-! The single-interval estimate on a periodic chart. The number of
initial intervals, the minimum index, and the required top margin
are chosen before the radius and the actual graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open NonGaussian Budget Height Filter StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open Region (position place place_position position_place position_step place_mem mem_iff)
open Height.Experiment (law)
open scoped ENNReal Classical

def Estimate (W : ℕ → Prop) (α τ K δ : ℝ) (k₀ k J : ℕ) :=
  ∃ i₀ R H : ℕ, ∀ {N s t : ℕ} {l : List Segment},
    Surface.Layout δ k₀ k N s t l →
    Admissible (dyadicLog (boxSum (XY.freeState betaChi))) α k₀ k J N l →
    (∀ e ∈ l, e.long = true ∧ W e.v ∧ R ≤ e.v) →
    H * 2^N ≤ s →
    ∀ᶠ P : Side in atTop, 2*(4*s+1) < P.val →
      ∀ (o x : Cube P) (q : Cube P → ℝ), Fresh (ball (4*s) o) q → x ∉ ball (3*s) o →
      ∀ (b : Surface.Face) (i : ℕ) (hi : i < l.length), i₀ ≤ i →
        let M := Height.mass law (((box (3*s)).filter (· ∈ Surface.part s N b)).image (place o))
          (Bridge.ordinary (Region.graph P) q x) (1-τ/2) l
          (Surface.events (Surface.chart s b) (position o) K 7 δ k₀ k l)
        M (i+1) ≤ ENNReal.ofReal (Long.cost (XY.freeState betaChi) τ k l[i]) * M i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
