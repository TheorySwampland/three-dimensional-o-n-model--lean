module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Fill
import Mathlib.Tactic.Linarith

/-! After any nonempty observation the paid markers can be extended to the final fixed cube at a cost proportional only to its size. This extra extension is needed solely for a nonempty terminal activity. -/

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

open Critical (mem_box_norm)
variable {R : ℕ}

theorem Guard.top (h : w.Guard a j V) (hv : V.Nonempty) (hV : V ⊆ box R)
    (hX : X ⊆ box R) (hK : 1 ≤ K) (hk : 64*R+32 ≤ K) :
    ∃ b, Growth a b (X.card * tax K) ∧ w.Marks b j X := by
  obtain ⟨y,hy⟩ := hv
  have hp := w.positive_pitch j
  induction X using Finset.induction_on with
  | empty => exact ⟨a,by simpa using Growth.identity a,fun i hi => (notMem_empty i hi).elim⟩
  | @insert x X hx ih =>
    obtain ⟨b,hb,hb'⟩ := ih ((subset_insert ..).trans hX)
    obtain ⟨i,hi,hd⟩ := (h.preserve hb) _ hy
    have he : dist x y ≤ 2*R := by
      rw [dist_eq_norm]
      linarith only [norm_sub_le x y,mem_box_norm.mp (hX (mem_insert_self ..)),
        mem_box_norm.mp (hV hy)]
    have hd₀ : dist (w.atCell j x) (b.point i) ≤ K*w.pitch j := by
      refine (dist_triangle _ (w.atCell j y) _).trans ?_
      have hf := (w.dist_cell j x y).trans
        (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) hp.le))
      linarith only [hd,hf,mul_le_mul_of_nonneg_right hk hp.le]
    have hc := grow b i (w.norm_cell j x) hp
      (hi.trans (le_mul_of_one_le_left hp.le hK)) hd₀ hK
    refine ⟨_,(hb.trans hc).raise ?_,?_⟩
    · rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    intro x₀ hx₀
    rcases mem_insert.mp hx₀ with rfl|hh
    · exact ⟨Sum.inr (),rfl,le_rfl⟩
    exact hc.preserve (hb' _ hh)

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
