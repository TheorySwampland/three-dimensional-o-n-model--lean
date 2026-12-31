module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Square

/-! Isolate the middle segment carrying all four thermal readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Lower.Duality
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Pressure.Thermal.Joint (state Compatible ports)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

set_option synthInstance.maxSize 1024


open Equator.Loop.Time.Lower.Duality.Thread (Four price label)
open Equator.Loop.Time.Lower.Duality.Aperture (Face)
open Equator.Loop.Time.Lower.Duality.Side (pulse)
open Equator.Loop.Time.Lower.Average.Defect (Layout)
open Planar.Recovery.Plane.Defect.Cell (board faces)
open Planar.Recovery.Plane.Balance.Heat.Board.Space (horizontal Rect)
open Equator.Loop.Time.Light.Slab.Inner (middle)
open UniqueCFT.Entropy

namespace Side

variable {X P : Type} [Fintype X] [Fintype P] (d : Double X) (n b k : ℕ)
    (e : P × P ≃ (Fin b → d.Ports n 1)) (w : Matrix P P ℝ)

private theorem inner_bound (read : d.SpinTable n → d.SpinTable n → ℂ)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) :
    ‖interior β d n b k e (w ⊗ₖ w) read p m L‖^2 ≤
      (weightedSum m p (blockTrace β d n b k e w read L)).re :=
  paired_square_bound (withIdle (Still d n b k) (w ⊗ₖ w))
    (line β d n b k e (loaded β d n read)) (line β d n b k e (loaded β d n read)ᵀ) p m L

theorem inner_bound_cell [eqX : DecidableEq X]
    (read : d.SpinTable n → d.SpinTable n → ℂ) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) :
    ‖interior β d n b k e (w ⊗ₖ w) read p m L‖^2 ≤
      (weightedSum m p (blockTrace β d n b k e w read L)).re := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  exact inner_bound β d n b k e w read p m L

end Side

variable {g : Layout} {J s₀ C M m n H : ℕ} {K : ℕ → ℝ} {ρ : ℝ}
  {B E : Finset Sweep.Site}

namespace Aperture

set_option maxHeartbeats 2500000 in
/-- The signed trace on the true rectangle is the product of two equal
boundary weights and the simultaneous reads of the middle segment. -/
theorem occupied (fit : g.Fits J K s₀ C M ρ m B E) (hJ : 0 < J)
    (R : Plate.Probe n) (hB : R.sites ⊆ B) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    (hp : Cancellation m H p) (a c : ℕ+) (w : Matrix (Face g n) (Face g n) ℝ)
    (he : g.u.val = g.b₀.val/2+(g.h+1)+g.b₀.val/2)
    (hl : g.k+g.b+g.k+1 = 2*g.L)
    (h : g.T.val = g.k+g.b+g.k+1+(g.k+g.b+g.k+1)+
      (g.k+g.b+g.k+1+(g.k+g.b+g.k+1))) :
    let A := label g.d g.b g.k n h
    ‖inside β g a c n w R p m‖^2 ≤
      ‖∑ x, ∑ y, ((price w x*price w y:ℝ):ℂ) *
        ∑ U : Rect n g.T.val g.d g.u,
          ((Strip.Board.Space.cylinder β U * Strip.Board.Space.cover β (A x) (horizontal U false) * Strip.Board.Space.cover β (A y) (horizontal U true) : ℝ) : ℂ) *
            Strip.Inner.value β (probes g R p) g.T g.d g.h
              (middle n g.T g.d g.u g.h (g.b₀.val/2) he U)‖ := by
  intro A
  let D := board g.d a g.u c false
  let e := faces g.d a g.u c false g.b n
  let read (x y : D.SpinTable n) := Strip.Plate.read β R (x ∘ Atlas.pick g a c) (y ∘ Atlas.pick g a c)
  let rows := Side.blockTrace β D n g.b g.k e w read g.L
  let f (x y : Four (Face g n × Face g n)) (U : Rect n g.T.val g.d g.u) :=
    Strip.Board.Space.cylinder β U * Strip.Board.Space.cover β (A x) (horizontal U false) * Strip.Board.Space.cover β (A y) (horizontal U true)
  let G (j r s t : ℤ) (U : Rect n g.T.val g.d g.u) :=
    let Z := Equator.Loop.Time.Lower.Duality.Column.pair g.d a g.u c n U
    ∏ i : Fin g.T.val, pulse D n read g.L j r s t i.val (Z i) (Z (i+1))
  have ht := Side.inner_bound_cell β D n g.b g.k e w read p m g.L
  refine ht.trans (Complex.re_le_norm _ |>.trans (le_of_eq (congrArg norm ?_)))
  refine Eq.trans (weightedSum_congr (F := rows) (G := fun j r s t =>
    ∑ x, ∑ y, ((price w x * price w y:ℝ):ℂ) * ∑ U, (f x y U : ℂ) * G j r s t U) ?_) ?_
  · intro j r s t hj hr hs ht'
    exact rect_sum β g.d a g.u c g.b g.k n w read hl h
      (hj.trans_lt fit.depth_room) (hr.trans_lt fit.depth_room)
      (hs.trans_lt fit.depth_room) (ht'.trans_lt fit.depth_room)
  rw [weightedSum_rows m p (price w) f G]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (_ * ·) (Finset.sum_congr rfl fun U _ => congrArg (_ * ·) ?_)
  exact signal β fit hJ R hB p hp a c U he

end Aperture


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
