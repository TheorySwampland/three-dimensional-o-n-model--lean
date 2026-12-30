module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stage.Test
import Mathlib.Tactic.Linarith

/-! An admissible mirror height and the common coarse and fine readings of its alarm pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Stage

open MeasureTheory Reference Carrier Readout
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (carryWord)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Real (sqrt)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {x y : Layer A} {v : Parameters}
    {K M m r t R : ℕ} {θ ζ U : ℝ} {X Y : Level K}
    {j : Fin (K^2+1)} {e : Bool × Bool} {z : Site}
    {F : Frame v β x m r R θ} {G : Frame v β y m r R θ} {l : ℕ}

/-- A single comparison for a fixed pair of translated tests. -/
structure Crossing (F : Frame v β x m r R θ) (G : Frame v β y m r R θ)
    (X Y : Level K) (M t l : ℕ) (ζ U : ℝ) (j : Fin (K^2+1)) (e : Bool × Bool) : Prop where
  plan : Plan A v K m t θ ζ
  old : Fits v m r R t X
  next : Fits v m r R t Y
  advance : Advance v M m r t ζ X Y
  leap : Leap v M l r
  room : 64*(X.wall j+1) ≤ l
  size : 2*(Y.bands.edge j+m+1) ≤ l
  left : x.first (X.wall j) (F.test X j e) ≤ U
  right : x.second (X.wall j) (F.test X j e) ≤ U
  paid : G.Priced X U
  reserve : v.d^v.a ≤ U

def Frame.transfer (F : Frame v β x m r R θ) (L : Passage v M x y)
    (Y : Level K) (l : ℕ) (j : Fin (K^2+1)) (e : Bool × Bool) (w : Word A R) : ℝ :=
  Lift.along L.rule (paired l (F.test Y j e)) (Carrier.extend w)

namespace Crossing

variable (h : Crossing F G X Y M t l ζ U j e)

include h

theorem earlier : Earlier v l (X.wall j) (F.test Y j e) (F.test X j e) :=
  F.earlier h.old h.advance h.room h.size e

theorem length : 8*l ≤ v.n :=
  (Nat.le_mul_of_pos_left _ (width_pos M)).trans (h.leap.room.trans h.leap.inner)

theorem pole_mem : pole l ∈ box v.n := by
  rw [Critical.mem_box_norm,pole_norm]
  exact_mod_cast (by have := h.length; omega : 2*l ≤ v.n)

theorem core : Y.bands.core j < l := by
  have := h.size
  have := Y.bands.inside j
  omega

theorem place : moveBox (pole l) (box (Y.bands.core j)) ⊆ box v.n := by
  apply inside_move
  rw [pole_norm]
  exact_mod_cast (by have := h.length; have := h.core; omega : 2*l+Y.bands.core j ≤ v.n)

theorem pair : Represents (flag (F.pair Y l j e)) (paired l (F.test Y j e)) :=
  F.pair_represents h.next h.pole_mem j e

theorem table (L : Passage v M x y) :
    Represents (F.transfer L Y l j e) (Lift.along L.rule (paired l (F.test Y j e))) := by
  have hf := Lift.reads L.rule h.earlier.read
  rw [Lift.region_box] at hf
  have hl := h.leap.positive
  have h₁ := h.leap.room.trans h.leap.inner
  have h₂ := h.next.outer
  exact hf.table (Critical.Cut.box_subset
    ((Lift.combine_le M (by omega : 4*l < 8*l)).trans (by omega)))

theorem gross_first (L : Passage v M x y) :
    gross y.p (F.transfer L Y l j e) = chance x.p (box R) (F.pair Y l j e) :=
  ((h.table L).gross_eq y.p).trans ((L.first.carries h.earlier.read).trans (h.pair.chance_eq x.p).symm)

theorem gross_second (L : Passage v M x y) :
    gross y.q (F.transfer L Y l j e) = chance x.q (box R) (F.pair Y l j e) :=
  ((h.table L).gross_eq y.q).trans ((L.second.carries h.earlier.read).trans (h.pair.chance_eq x.q).symm)

end Crossing

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
