module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Physical
import Mathlib.Tactic.Positivity

/-! Keep each site at its first scale when a pressure level moves to a coarser mesh. -/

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

structure Cloud where
  I : Type
  finite : Fintype I
  point : I → Space
  height : I → ℝ
  pos : ∀ i, 0 < height i

attribute [instance] Cloud.finite

namespace Cloud

variable (c u : Cloud)

def add : Cloud where
  I := c.I ⊕ u.I
  finite := inferInstance
  point := Sum.elim c.point u.point
  height := Sum.elim c.height u.height
  pos := Sum.rec c.pos u.pos

def root (z : Space) (hs : 0 < s) : Cloud :=
  ⟨Unit,inferInstance,fun _ => z,fun _ => s,fun _ => hs⟩

def actual (g : Graph) : Cloud :=
  ⟨Fin g.word.1,inferInstance,g.point,g.initialScale,g.initial_pos⟩

def cost (c : Cloud) (D : ℝ) := total c.point c.height D

def Contains (c : Cloud) (z : Space) (s : ℝ) :=
  ∃ i : c.I, c.point i = z ∧ c.height i ≤ s

theorem member (c : Cloud) (i : c.I) : c.Contains (c.point i) (c.height i) :=
  ⟨i,rfl,le_rfl⟩

theorem Contains.first {c : Cloud} (h : c.Contains z s) (u : Cloud) :
    (c.add u).Contains z s := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨.inl i,hi,he⟩

theorem Contains.second {u : Cloud} (h : u.Contains z s) (c : Cloud) :
    (c.add u).Contains z s := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨.inr i,hi,he⟩

theorem lower (D : ℝ) : 0 ≤ c.cost D := Atlas.Gap.nonneg ..

theorem mono (h : s ≤ D) : c.cost s ≤ c.cost D :=
  setIntegral_mono_set (Atlas.Gap.integrable c.pos c.point D)
    (Filter.Eventually.of_forall fun _ => div_nonneg measureReal_nonneg (by positivity))
    (Filter.Eventually.of_forall (Ioc_subset_Ioc_right h))

theorem dominate (h : ∀ i, u.Contains (c.point i) (c.height i)) (D : ℝ) :
    c.cost D ≤ u.cost D := Atlas.Gap.dominate c.pos u.pos h D

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end
