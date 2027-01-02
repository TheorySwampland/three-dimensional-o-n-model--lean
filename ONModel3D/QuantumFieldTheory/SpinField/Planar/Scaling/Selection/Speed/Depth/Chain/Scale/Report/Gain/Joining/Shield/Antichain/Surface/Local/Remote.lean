module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Guard
import Mathlib.Tactic.Linarith

/-! Allow distant observations to keep their original common anchor until they are used for the first time. -/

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
variable {R : ℝ}

def Remote (a : Cloud) (j : ℕ) (R : ℝ) (V : Finset Site) :=
  ∀ x ∈ V, ∃ i : a.I, a.height i ≤ w.pitch j ∧
    dist (w.atCell j x) (a.point i) ≤ R*w.pitch j

variable {w}

theorem Guard.remote (h : w.Guard a j V) (hr : 32 ≤ R) : w.Remote a j R V := by
  intro x hx
  obtain ⟨i,hi,hd⟩ := h x hx
  exact ⟨i,hi,hd.trans (mul_le_mul_of_nonneg_right hr (w.positive_pitch _).le)⟩

theorem Remote.preserve (h : w.Remote a j R V) (hg : Growth a b A₀) :
    w.Remote b j R V := by
  intro x hx
  obtain ⟨i,hi,he⟩ := h x hx
  obtain ⟨k,hk,hk'⟩ := hg.kept i
  exact ⟨k,hk'.trans hi,hk.symm ▸ he⟩

theorem Remote.union (h : w.Remote a j R V) (h' : w.Remote a j R X) :
    w.Remote a j R (V ∪ X) :=
  fun x hx => (mem_union.mp hx).elim (h x) (h' x)

theorem Remote.up (h : w.Remote a j R V) (hw : 2 ≤ W) (hr : 32 ≤ R) :
    w.Remote a (j+1) R (V.image (index 0 m)) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi,he⟩ := h x hx
  have hp := w.positive_pitch j
  have hq := w.positive_pitch (j+1)
  have hs : w.pitch j * 2 ≤ w.pitch (j+1) := by
    rw [pitch_succ]
    exact mul_le_mul_of_nonneg_left hw hp.le
  refine ⟨i,hi.trans (by linarith only [hs,hp]),?_⟩
  refine (dist_triangle _ (w.atCell j x) _).trans ?_
  linarith only [w.child j x,he,mul_le_mul_of_nonneg_left hs
    (show 0 ≤ R by linarith only [hr]),mul_le_mul_of_nonneg_right hr hq.le]

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
