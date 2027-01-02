module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Local.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Root
import Mathlib.Tactic.Linarith

/-! Only contacts chosen by new objects are converted to exact markers. Charge the logarithmic distance once per such contact. -/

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

variable {w}

theorem Remote.mark (h : w.Remote a j R V) (hX : X ⊆ V) (hr : 1 ≤ R) :
    ∃ b, Growth a b (X.card * tax R) ∧ w.Marks b j X := by
  induction X using Finset.induction_on with
  | empty =>
    exact ⟨a,by simpa using Growth.identity a,fun x hx => (notMem_empty x hx).elim⟩
  | @insert x X hx ih =>
    obtain ⟨b,hb,hb'⟩ := ih (fun _ hu => hX (mem_insert_of_mem hu))
    obtain ⟨i,hi,hd⟩ := (h.preserve hb) x (hX (mem_insert_self ..))
    have hp := w.positive_pitch j
    have hg := grow b i (w.norm_cell j x) hp
      (hi.trans (le_mul_of_one_le_left hp.le hr)) hd hr
    refine ⟨_,(hb.trans hg).raise ?_,?_⟩
    · rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact ⟨Sum.inr (),rfl,le_rfl⟩
    exact hg.preserve (hb' y hy)

theorem pitch_lower (w : Window m) (hw : 1 ≤ W) (j : ℕ) : w.pitch 0 ≤ w.pitch j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [pitch_succ]
    exact ih.trans (le_mul_of_one_le_right (w.positive_pitch _).le hw)

theorem zero_cell (w : Window m) (j : ℕ) : w.atCell j 0 = w.atCell 0 0 := by
  induction j with
  | zero => exact rfl
  | succ j ih =>
    rw [← cell_center]
    simpa only [Stress.Fixed.Construction.Mesh.Root.Block.center,smul_zero,zero_add] using ih

theorem Remote.box (h : a.Contains (w.atCell 0 0) (w.pitch 0))
    (hw : 1 ≤ W) {n : ℕ} (hv : V ⊆ box n) (hd : 32*n ≤ R) :
    w.Remote a j R V := by
  intro x hx
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i,he.trans (w.pitch_lower hw j),?_⟩
  rw [hi,← w.zero_cell j]
  refine (w.dist_cell j x 0).trans ?_
  rw [dist_zero_right,mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Critical.mem_box_norm.mp (hv hx))
      (by norm_num : (0:ℝ) ≤ 32)).trans hd) (w.positive_pitch _).le

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
