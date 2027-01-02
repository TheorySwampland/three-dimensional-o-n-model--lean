module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Network
import Mathlib.Tactic.Linarith

/-! Any subset of the actual retained child support can be attached at its original scale using its certified enclosing parent. Only the selected subset is charged. -/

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
open Precision.Circuit.Rebase (Inside)
variable {w}

def Marks (w : Window m) (a : Cloud) (j : ℕ) (X : Finset Site) :=
  ∀ x ∈ X, a.Contains (w.atCell j x) (w.pitch j)

theorem Marks.preserve (h : w.Marks a j X) (hg : Growth a b A₀) :
    w.Marks b j X := fun x hx => hg.preserve (h x hx)

theorem Marks.guard (h : w.Marks a j X) : w.Guard a j X := by
  intro x hx
  obtain ⟨i,hi,he⟩ := h x hx
  refine ⟨i,he,?_⟩
  rw [hi,dist_self]
  exact mul_nonneg (by norm_num) (w.positive_pitch _).le

theorem Guard.fill (h : w.Guard a (j+1) Y) (g : Geometry m H r u δ)
    (hX : Inside m r δ X Y) (hK : 1 ≤ K) (hw : 64*W ≤ K) :
    ∃ b, Growth a b (X.card * tax K) ∧ w.Marks b j X := by
  induction X using Finset.induction_on with
  | empty =>
    exact ⟨a,by simpa using Growth.identity a,fun x hx => (notMem_empty x hx).elim⟩
  | @insert x X hx ih =>
    obtain ⟨b,hb,hb'⟩ := ih (fun _ hu => hX _ (mem_insert_of_mem hu))
    obtain ⟨y,hy,he⟩ := w.registered g hX (mem_insert_self x X) j
    obtain ⟨i,hi,hd⟩ := (h.preserve hb) y hy
    have hp := w.positive_pitch j
    have hl : 64*w.pitch (j+1) ≤ K*w.pitch j := by
      rw [pitch_succ,mul_comm (w.pitch j),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw hp.le
    have hd₀ : dist (w.atCell j x) (b.point i) ≤ K*w.pitch j :=
      (dist_triangle _ (w.atCell (j+1) y) _).trans (by linarith only [hd,he,hl])
    have hc := grow b i (w.norm_cell j x) hp
      (hi.trans (by linarith only [hl,w.positive_pitch (j+1)])) hd₀ hK
    refine ⟨_,(hb.trans hc).raise ?_,?_⟩
    · rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact ⟨Sum.inr (),rfl,le_rfl⟩
    exact hc.preserve (hb' y hy)

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
