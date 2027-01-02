module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Inner.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Pins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coarsen
import Mathlib.Tactic.Linarith

/-! An inactive word occupies the closed inner cells at its actual width. The measured region fits strictly inside each unit cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Critical Reference MeasureTheory Network Network.Flow
open Experiment.Reading (groupedReader)
open Shield.Zoom (Watches)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Precision.Chart.Child (inside inside_lt)
open Acceleration.Support (Fiber)
open Shield.Spectator.Placed (Outside)
open Shield.Spectator.Free (Clear data rescale stretch stretch_mul)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {V Y : Finset Site}
    {u u₁ r a : ℝ} {m ℓ : ℕ} {W : Reader A}

set_option maxHeartbeats 800000

def zone (m : ℕ) (u : ℝ) (V : Finset Site) : Set (Point 2) :=
  {x | ∃ i ∈ V, ‖x - embed i‖ ≤ Precision.Chart.Child.inside m u}

theorem zone_far (hd : Disjoint V Y) (x : Point 2) (hx : x ∈ zone m u V)
    (i : Site) (hi : i ∈ Y) : 1-Precision.Chart.Child.inside m u ≤ ‖x - embed i‖ := by
  obtain ⟨z,hz,hx⟩ := hx
  have he : z ≠ i := fun h => disjoint_left.mp hd hz (h.symm ▸ hi)
  have ht := (Acceleration.Start.spacing he).trans
    (norm_sub_le_norm_sub_add_norm_sub _ x _)
  rw [norm_sub_rev _ x] at ht
  linarith only [ht,hx]

theorem zone_outside (hu : u < 1/2) (hd : Disjoint V Y) :
    Outside Y (zone m u V) := by
  intro x hx i hi
  refine lt_of_lt_of_le ?_ (zone_far hd x hx i hi)
  linarith only [inside_lt m hu]

theorem margin (h : u₁ + (Slot.scale F ℓ).val * Precision.Chart.Child.inside m u < (Slot.scale F ℓ).val) :
    (stretch F ℓ).val * u₁ + Precision.Chart.Child.inside m u < 1 := by
  have hh := mul_lt_mul_of_pos_left h (stretch F ℓ).property
  rw [mul_add,← mul_assoc,stretch_mul,one_mul] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
