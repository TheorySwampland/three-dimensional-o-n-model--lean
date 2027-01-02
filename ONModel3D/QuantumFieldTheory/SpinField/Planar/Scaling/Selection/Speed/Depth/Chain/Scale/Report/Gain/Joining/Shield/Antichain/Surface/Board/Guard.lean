module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Sweep
import Mathlib.Tactic.Linarith

/-! A retained support needs only one nearby older marker per site. No marker is introduced at an unobserved parent unless it is newly reached by an actual arrival. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Finset
open Shield.Lattice (size size_pos size_later size_self axis axis_dist axis_mul point)
open Stress.Fixed.Construction.Mesh.Root.Block (width index center)
open Acceleration.Register (Geometry width_real)
open scoped Classical
set_option maxHeartbeats 900000

namespace Window

variable {m j : ℕ} {r H u δ d : ℝ} {L : Experiment.Layout m} {A : Finset L.Index}
    {X Y V : Finset Site} {x y : Site}
    (w : Window m)
local notation "W" => (width m:ℝ)
open Seed.Cap.Occupied.History (Cloud)
open Seed.Cap.Occupied.History.Cloud (Growth tax grow)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
variable {a b c : Cloud} {A₀ K : ℝ}

def Guard (a : Cloud) (j : ℕ) (V : Finset Site) :=
  ∀ x ∈ V, ∃ i : a.I, a.height i ≤ w.pitch j ∧
    dist (w.atCell j x) (a.point i) ≤ 32*w.pitch j

variable {w}

theorem Guard.preserve (h : w.Guard a j V) (hg : Growth a b A₀) :
    w.Guard b j V := by
  intro x hx
  obtain ⟨i,hi,he⟩ := h x hx
  obtain ⟨k,hk,hk'⟩ := hg.kept i
  exact ⟨k,hk'.trans hi,hk.symm ▸ he⟩

theorem Guard.union (h : w.Guard a j V) (h' : w.Guard a j X) :
    w.Guard a j (V ∪ X) := by
  intro x hx
  exact (mem_union.mp hx).elim (h x) (h' x)

theorem Guard.insert (h : w.Guard a j V)
    (hz : a.Contains (w.atCell j x) (w.pitch j)) :
    w.Guard a j (insert x V) := by
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · obtain ⟨i,hi,he⟩ := hz
    refine ⟨i,he,?_⟩
    rw [hi,dist_self]
    exact mul_nonneg (by norm_num) (w.positive_pitch _).le
  exact h _ hy

theorem Guard.up (h : w.Guard a j V) (hw : 2 ≤ W) :
    w.Guard a (j+1) (V.image (index 0 m)) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi,he⟩ := h x hx
  have hp := w.positive_pitch j
  have hs : w.pitch j * 2 ≤ w.pitch (j+1) := by
    rw [pitch_succ]
    exact mul_le_mul_of_nonneg_left hw hp.le
  refine ⟨i,hi.trans (by linarith only [hs,hp]),?_⟩
  refine (dist_triangle _ (w.atCell j x) _).trans ?_
  linarith only [he,hs,w.child j x]

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
