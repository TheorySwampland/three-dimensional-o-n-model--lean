module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Labels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A short packet can register at just one parent. Every fine
collision still prevents separation from that site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure.Geometry
open Spherical.Atlas (Cell)
variable {J : Type} {n b K : ℕ} {A : ℝ} {ha : 0 ≤ A} {hb : 0 < b}
    (q : Labels n b ha hb J) (hn : 0 < n) (hb' : 3 ≤ b) (hA : 16 ≤ A)

private theorem below {X : Type} {u : Finset (Object X)} {i : Object X} {x : X}
    (hi : i ∈ u) (hx : x ∈ region id i) : x ∈ unionChild u :=
  mem_biUnion.mpr ⟨i,hi,hx⟩

include hn hA in
theorem collision {j : J} (hj : j ∈ q.domain) {i : Object (Cell (n*b))}
    (hi : i ∈ q.label j) {y : Cell (n*b)} (hy : y ∈ region id i)
    {x : Cell (n*b)} (hx : (Spherical.Pressure.Geometry.close n b A ha).clash x y) :
    ∃ z ∈ q.site j, (contact n A ha).clash (Cell.parent hb x) z := by
  obtain ⟨z,hz,hd⟩ := (q.move j hj).located hn hA (q.inside _ hj)
    (x := y) (below hi hy)
  refine ⟨z,hz,?_⟩
  change dist (Cell.parent hb x).center z.center ≤ A/n
  change dist x.center y.center ≤ A/(3*n) at hx
  refine (dist_triangle _ x.center _).trans ?_
  rw [dist_comm _ x.center]
  refine (add_le_add (Cell.parent_dist hb x) ((dist_triangle _ y.center _).trans
    (add_le_add hx hd))).trans ?_
  field_simp
  linarith

theorem parents (q : Labels n b ha hb J) (hn : 0 < n) (hb' : 3 ≤ b) (hA : 16 ≤ A) :
    Parents (q.registration hn hb' hA) (Cell.parent hb)
      (Spherical.Pressure.Geometry.close n b A ha) (region id) where
  nonempty _ hi := (region_connected active_connected hi).1
  contact _ _ := parent_close (by linarith) hn hb
  touches _ hj _ hi _ hy _ := collision q hn hA hj hi hy

def Uniform (b : ℕ) (A : ℝ) (K : ℕ) :=
  (∀ n > 0, ∀ x : Cell n, (zone A x).card ≤ K) ∧
    ∀ n > 0, ∀ x : Cell n, (zone (A*b) x).card ≤ K

theorem uniform (A : ℝ) (b : ℕ) : ∃ K, Uniform b A K := by
  obtain ⟨K,hK⟩ := neighborhood A
  obtain ⟨L,hL⟩ := neighborhood (A*b)
  exact ⟨max K L,fun n hn x => (hK n hn x).trans (le_max_left _ _),
    fun n hn x => (hL n hn x).trans (le_max_right _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
