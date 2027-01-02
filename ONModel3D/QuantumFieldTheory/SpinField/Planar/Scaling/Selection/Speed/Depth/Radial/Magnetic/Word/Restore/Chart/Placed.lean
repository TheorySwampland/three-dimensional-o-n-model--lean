module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Occurs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Only
import Mathlib.Tactic.Linarith

/-! One uniform charge and one actual antichain serve the whole measured sequence and every singleton comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart

open Finset Filter Critical
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Network.Diagram (radius_triangle radius_distance_comm)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical
open Shield.Cascade
open Shield.Cascade.Placement (mesh shell)
open Shield.Frontier.Letter.Physical
open Shield.Zoom (Cluster)
open Shield.Lattice (Regular point size)
open Experiment (Layout)
attribute [local instance 2000] indexDecidable stopDecidable
open Translation (Tilt)
open Recovery.Letter (Word)
open TreeLaw (charts)
open StatisticalMechanics (eventually_subset_box)

variable {m : ℕ}

theorem placed (hm : 0 < m) (H : ℝ) (hH : 100 ≤ H) :
    ∃ K ≥ (1:ℝ), ∀ {I : Type} [Fintype I] {p : I → Spot} {d : I → ℕ} {n : ℕ} {t : ℝ}
      (C : Chart m n H t p d) (_ : Wide p) (ht : 100 ≤ t) (i₀ : ℕ)
      {B : Type} [MeasurableSpace B] (T : ℕ → Tilt (Word B m)) {S : ℕ → ℕ},
      Tendsto S atTop atTop →
      ∃ r : ℕ, ∀ᶠ j in atTop, ∃ A : Finset (charts (T j) (S j) j).Index,
        ∃ a : Placement.Layout A (spacing m n i₀) (label p d) (sizeAt p d ht)
          (C.level i₀) C.u C.z, C.Ready ht i₀ r K a := by
  obtain ⟨K,_,h⟩ := priced hm H hH
  obtain ⟨M,hM,hl⟩ := single_price hm H
  refine ⟨max K M,hM.trans (le_max_right ..),?_⟩
  intro I _ p d n t C hw ht i₀ B _ T S hS
  refine ⟨baseBox p d t (spacing m n i₀),?_⟩
  filter_upwards [C.occurs i₀ T hS] with j hj
  obtain ⟨ha,hd,hi⟩ := C.leaf_index hj hH hw ht (regular (T j) (S j) j) Layout.forest_separate
  refine ⟨support hj,layout hj hH hw ht,ha,hd,hi,together hj hm hH ht,?_,?_⟩
  · exact (h hj ht).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (add_nonneg (expense_nonneg ..) (mul_nonneg (Real.log_nonneg (by linarith only [ht]))
        (Nat.cast_nonneg _))))
  intro i
  obtain ⟨l,hl',hc,hb⟩ := hl hj hH hw ht i
  exact ⟨l,hl',hc,hb.trans (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
