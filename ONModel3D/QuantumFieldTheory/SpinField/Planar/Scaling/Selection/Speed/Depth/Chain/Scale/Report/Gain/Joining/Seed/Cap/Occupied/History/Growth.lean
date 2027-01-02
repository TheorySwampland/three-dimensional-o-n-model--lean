module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Connect
import Mathlib.Tactic.Ring

/-! Bound the cost of enlarging the site record in the presence of any already retained graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History

open Network Network.Flow Spherical
open Spherical.Atlas (Space area)
open Spherical.Atlas.Gap (cover total mass density)
open Spherical.Mixed (Graph)
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric
open scoped Classical

variable {s t L D d : ℝ} {z : Space}

open Spherical.Atlas.Gap (outerCost outerCost_pos)
open Real (log)

namespace Cloud

variable {a b c : Cloud} {A B : ℝ}

structure Growth (a b : Cloud) (A : ℝ) : Prop where
  kept : ∀ i, b.Contains (a.point i) (a.height i)
  bound : ∀ u : Cloud, ∀ D ≤ (1:ℝ), (b.add u).cost D ≤ (a.add u).cost D + A

theorem Growth.identity (a : Cloud) : Growth a a 0 :=
  ⟨a.member,fun _ _ _ => (add_zero _).symm.le⟩

theorem Growth.preserve (h : Growth a b A) (hz : a.Contains z s) :
    b.Contains z s := by
  obtain ⟨i,rfl,hi⟩ := hz
  obtain ⟨j,hj,he⟩ := h.kept i
  exact ⟨j,hj,he.trans hi⟩

theorem Growth.raise (h : Growth a b A) (he : A ≤ B) : Growth a b B :=
  ⟨h.kept,fun u D hd => (h.bound u D hd).trans (add_le_add le_rfl he)⟩

theorem Growth.trans (h : Growth a b A) (h' : Growth b c B) : Growth a c (A+B) := by
  refine ⟨fun i => h'.preserve (h.kept i),?_⟩
  intro u D hd
  exact (h'.bound u D hd).trans
    ((add_le_add (h.bound u D hd) le_rfl).trans_eq (add_assoc ..))

theorem rotate (a b c : Cloud) (D : ℝ) :
    ((a.add b).add c).cost D ≤ ((a.add c).add b).cost D := by
  apply dominate
  rintro ((i|i)|i)
  · exact ⟨.inl (.inl i),rfl,le_rfl⟩
  · exact ⟨.inr i,rfl,le_rfl⟩
  exact ⟨.inl (.inr i),rfl,le_rfl⟩

theorem grow (a : Cloud) (i : a.I) (hz : ‖z‖ = 1) (hs : 0 < s)
    (hi : a.height i ≤ L*s) (ht : dist z (a.point i) ≤ L*s) (hL : 1 ≤ L) :
    Growth a (a.add (root z hs)) (tax L) := by
  refine ⟨fun j => (a.member j).first _,?_⟩
  intro u D hd
  exact (rotate ..).trans ((a.add u).link (.inl i) hz hs hi ht hL hd)

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end
