module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Buffer.Antichain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Buffer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Target
import Mathlib.Tactic.Linarith

/-! Pairwise disjoint bands suffice for simultaneous placement at all selected depths. The common box and both charges use the original chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart

open Finset Filter Critical
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Shield.Cascade
open Shield.Frontier.Letter.Physical
open Shield.Zoom (Cluster)
open Shield.Lattice (Regular)
open Experiment (Layout)
open Ancestor (names)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}

open Translation (Tilt)
open Recovery.Letter (Word)
open TreeLaw (charts)

theorem buffered_placed (hm : 0 < m) (H : ℝ) (hH : 100 ≤ H) :
    ∃ K ≥ (1:ℝ), ∀ {I : Type} [Fintype I] {p : I → Spot} {d : I → ℕ} {n : ℕ} {t : ℝ}
      (C : Chart m n H t p d) (_ : (Set.univ : Set (Position d)).PairwiseDisjoint (band p d t))
      (ht : 100 ≤ t) (i₀ : ℕ)
      {B : Type} [MeasurableSpace B] (T : ℕ → Tilt (Word B m)) {S : ℕ → ℕ},
      Tendsto S atTop atTop →
      ∃ r : ℕ, ∀ᶠ j in atTop, ∃ A : Finset (charts (T j) (S j) j).Index,
        ∃ a : Placement.Layout A (spacing m n i₀) (label p d) (sizeAt p d ht)
          (C.level i₀) C.u C.z, C.Ready ht i₀ r K a := by
  obtain ⟨K,_,h⟩ := priced hm H hH
  obtain ⟨M,hM,hl⟩ := Buffer.price hm H
  refine ⟨max K M,hM.trans (le_max_right ..),?_⟩
  intro I _ p d n t C hw ht i₀ B _ T S hS
  refine ⟨baseBox p d t (spacing m n i₀),?_⟩
  filter_upwards [C.occurs i₀ T hS] with j hj
  have hr := regular (T j) (S j) j
  let a := Buffer.layout hj hH hw ht
  refine ⟨support hj,a,node_only hj,Buffer.apart hj hH hw ht hr Layout.forest_separate,
    interior hj hH ht hr,together hj hm hH ht,?_,?_⟩
  · exact (h hj ht).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (add_nonneg (expense_nonneg ..) (mul_nonneg (Real.log_nonneg (by linarith only [ht]))
        (Nat.cast_nonneg _))))
  intro i
  obtain ⟨l,hl',hc,hb⟩ := hl (C := C) hH a i
  exact ⟨l,hl',hc,hb.trans (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
