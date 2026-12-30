module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Rank
import Mathlib.Tactic.Abel

/-! Fine letters in one slice come from a window of their parent
cells. If the slice extends past the boxes, the remaining letters
come from the shared exterior record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (combine)
open Reflect (slice partialField windowField)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {a d : ℕ} {i j z : Site}

theorem parent (hj : j ∈ Trace.window a z) (hz : z ∈ Trace.window m (width m • i))
    (hd : a ≤ d*width m) : Block.index 0 m j ∈ Trace.window d i := by
  apply Block.mem_ball.mp
  rw [Block.ball,Block.center,zero_add]
  exact between hj hz (by omega)

theorem point_window (m : ℕ) (i : Site) (z : ↥(box m)) :
    Tape.point m i z.val ∈ Trace.window m (width m • i) :=
  (StatisticalMechanics.mem_move _ _).mpr z.property

theorem ancestor {m : ℕ} (i : Site) : i ∈ Trace.window m (width m • Block.index 0 m i) := by
  simpa only [Trace.window,Block.tile,Block.center,zero_add] using Block.index_mem 0 m i

theorem shift_window (i : Site) {j : Site} {d : ℕ} (hj : j ∈ box d) :
    i+j ∈ Trace.window d i := (StatisticalMechanics.mem_move i _).mpr hj

namespace Tape.Presents

variable [Fintype Ω] [Fintype Θ] [Nonempty U] [MeasurableSpace U] [MeasurableSpace V]
    {J : Joint Ω Θ U V R' R} {u : Letters U} {v : Letters V}
    {F : ∀ k, Word U k → ℝ} {κ D : ℝ}
variable {x y : Ω} (h : W.Presents J u v F p l L' L κ D)
include h

theorem same_letter (hj : Block.index 0 m j ∈ box (8*R))
    (he : W.cell ⟨Block.index 0 m j,hj⟩ x = W.cell ⟨Block.index 0 m j,hj⟩ y) :
    Carrier.extend (J.X x) j = Carrier.extend (J.X y) j := by
  let k : Cell R := ⟨_,hj⟩
  have hu := (h.inside x k (Tree.offset m j)).trans
    ((congrArg (fun c => W.input c (Tree.offset m j)) he).trans (h.inside y k (Tree.offset m j)).symm)
  have hz : point m k.val (Tree.offset m j).val = j :=
    by dsimp [point,Tree.offset,k]; abel
  rwa [hz] at hu

theorem window_letter (hj : Block.index 0 m j ∈ Trace.window d i)
    (hd : W.extra x = W.extra y ∨ Trace.window d i ⊆ box (8*R))
    (hc : ∀ k : Cell R, k.val ∈ Trace.window d i → W.cell k x = W.cell k y) :
    Carrier.extend (J.X x) j = Carrier.extend (J.X y) j := by
  by_cases hh : Block.index 0 m j ∈ box (8*R)
  · exact h.same_letter hh (hc ⟨_,hh⟩ hj)
  exact h.outside _ _ (hd.resolve_right (fun hf => hh (hf hj))) _
    (fun he => hh (Tree.index_iff.mpr he))

theorem agreement (ha : a ≤ d*width m)
    (hd : W.extra x = W.extra y ∨ Trace.window d (Block.index 0 m i) ⊆ box (8*R))
    (hc : ∀ k : Cell R, k.val ∈ Trace.window d (Block.index 0 m i) → W.cell k x = W.cell k y) :
    slice i a (J.X x) = slice i a (J.X y) := by
  funext j
  exact h.window_letter (parent (shift_window _ j.property) (ancestor _) ha) hd hc

theorem block_local (ha : 3*L' ≤ d*width m) (hd : Trace.window d i ⊆ box (8*R))
    (hc : ∀ k : Cell R, k.val ∈ Trace.window d i → W.cell k x = W.cell k y) :
    block J m F L' i x = block J m F L' i y := by
  refine sum_congr rfl fun z hz => sum_congr rfl fun k hk => congrArg (F k) ?_
  funext u
  exact h.window_letter (parent (shift_window _ u.property) (point_window m i ⟨z,hz⟩)
    ((Nat.le_of_lt_succ (mem_range.mp hk)).trans ha)) (Or.inr hd) hc

theorem outer (he : W.extra x = W.extra y)
    (hc : ∀ k : Cell R, k.val ∉ box (3*R) → W.cell k x = W.cell k y)
    (hj : j ∉ box (combine (3*R) m)) :
    Carrier.extend (J.X x) j = Carrier.extend (J.X y) j := by
  by_cases hh : Block.index 0 m j ∈ box (8*R)
  · exact h.same_letter hh (hc ⟨_,hh⟩ (fun hu => hj (Tree.index_iff.mp hu)))
  exact h.outside _ _ he _ (fun hu => hh (Tree.index_iff.mpr hu))

end Tape.Presents

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
