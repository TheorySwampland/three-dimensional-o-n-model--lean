module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip.Piece

/-! Carry separation and nesting from two distinct original sites to any of their retained intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip

open Network Network.Flow
open Network.Flow.Mark (Book)
open Critical (Spacing)
open Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {κ : Type} {F : Frame κ}
    {B : Spacing} {a b c d : ℕ} {t : Item} {D : ℝ}

set_option maxHeartbeats 700000

variable {x g : Graph} {i k : Fin x.word.1} {j l : Fin g.word.1}
    {A : ℝ}

structure Native (D A : ℝ) (x : Graph) (i : Fin x.word.1) (g : Graph)
    (j : Fin g.word.1) : Prop where
  pole : x.pole i = g.pole j
  interval : Room.Fragment D A (x.word.2 i) (g.word.2 j)

theorem Native.refl (D A : ℝ) (g : Graph) (j : Fin g.word.1) : Native D A g j g j :=
  ⟨rfl,.refl ..⟩

theorem native (hD : 0 ≤ D) (hB : 1 ≤ B.val) (ha : a < b) (hb : b ≤ (g.word.2 j).marks) :
    Native D B.val (piece B g j a b) (0 : Fin 1) g j :=
  ⟨rfl,fragment hD hB ha hb⟩

namespace Native

variable (u : Native D A x i g j) (v : Native D A x k g l)
include u

theorem location : x.point i = g.point j := by
  rw [Graph.point,Graph.point,u.pole,u.interval.same]

theorem initial_bound : g.initialScale j ≤ x.initialScale i := by
  rw [Graph.initialScale,Graph.initialScale,u.interval.same]
  exact mul_le_mul_of_nonneg_left u.interval.first (Atlas.unit_pos _).le

theorem final_bound : x.finalScale A i ≤ g.finalScale A j := by
  rw [Graph.finalScale,Graph.finalScale,u.interval.same]
  exact mul_le_mul_of_nonneg_left u.interval.last (Atlas.unit_pos _).le

theorem inner_bound : g.holeScale D j ≤ x.holeScale D i := by
  rw [Graph.holeScale,Graph.holeScale,u.interval.same]
  exact mul_le_mul_of_nonneg_left u.interval.hole (Atlas.unit_pos _).le

include v

theorem separate (hD : 0 ≤ D) (h : g.Separate D A j l) : x.Separate D A i k := by
  rw [Graph.Separate,u.location,v.location]
  exact (add_le_add (mul_le_mul_of_nonneg_left u.final_bound hD)
    (mul_le_mul_of_nonneg_left v.final_bound hD)).trans_lt h

theorem enclosed (hD : 0 ≤ D) (h : g.Enclosed D A j l) : x.Enclosed D A i k := by
  rw [Graph.Enclosed,u.location,v.location]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left u.final_bound hD)).trans_lt
    ((show _ < _ from h).trans_le v.inner_bound)

theorem protected_pair (hD : 0 ≤ D) (h : g.Protected D A) (hne : j ≠ l) :
    x.Separate D A i k ∨ x.Enclosed D A i k ∨ x.Enclosed D A k i :=
  (h hne).imp (u.separate v hD) (Or.imp (u.enclosed v hD) (v.enclosed u hD))

end Native

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip
end
