module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Stable.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Stable
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Positive
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Stable

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open Collision Collision.Cloud
open Replica.Free (Dose)
open Collision.Ring (spinUnit spinUnit_pos)
open Removal (mark mark_cons mark_map)

variable {ν : State} {I : Type} {P N : List Dose} {x y : Dose}

theorem lattice_sign (hν : Active ν) (hp : Pos P) (hn : Pos N) :
    Removal.Sign (lattice ν P N) (P.length ≠ N.length) := by
  simpa only [lattice, List.length_map] using Newton.Reconstruction.sign hν (smear_all hp) (smear_all hn)

theorem lattice_halfPlane (hν : Active ν) :
    Stable.HalfPlane (fun w => 0 ≤ w) (lattice ν) := by
  refine (Newton.Reconstruction.window hν).congr ?_
  intro P N hp hn
  rw [← lattice_window]
  exact (Active.lattice_sign hν hp hn).1.symm

theorem lattice_remove (hν : Active ν) (hx : 0 ≤ x)
    (hp : Pos P) (hn : Pos N) :
    (lattice ν (x :: P) N).re ≤
      mark (fun y m => (lattice ν [x] [y]).re * (lattice ν P m).re) N := by
  have h := Newton.Reconstruction.bound hν (smear_positive hx) (smear_all hp) (smear_all hn)
  rw [Removal.Bound, mark_map] at h
  exact h

theorem lattice_edge (hν : Active ν) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : Pos P) (hn : Pos N) : Top.Edge (lattice ν) x y P N := by
  have h := Active.lattice_remove hν hy hn (show Pos (x :: P) from List.forall_mem_cons.mpr ⟨hx,hp⟩)
  rw [mark_cons, lattice_comm ν (y :: N), lattice_comm ν [y] [x], lattice_comm ν N P] at h
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hr := Newton.Reconstruction.reverse_bound hν (smear_positive hx) (smear_positive hy)
      (smear_all hp) (smear_all hn)
    rw [Removal.Reverse, mark_map] at hr
    have hr' : (lattice ν [x] [y]).re * (lattice ν P N).re ≤
        (lattice ν (x :: P) (y :: N)).re +
        mark (fun w m => (lattice ν [w] [y]).re * (lattice ν (x :: m) N).re) P := hr
    linarith only [hr']
  · refine sub_le_iff_le_add'.mpr (h.trans_eq ?_)
    apply congrArg ((lattice ν [x] [y]).re * (lattice ν P N).re + ·)
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only
      rw [lattice_comm ν [y], lattice_comm ν N]

theorem lattice_result (hν : Active ν) (p n : I → Dose)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i) :
    Stable.Result (fun P N => lattice ν (P.map p) (N.map n)) where
  symmetric := {
    perm := fun hP hN => lattice_perm ν (hP.map p) (hN.map n)
    neutral := fun P N h => (Active.lattice_sign hν (Cloud.pos_map hp P) (Cloud.pos_map hn N)).2.2
      (by simpa only [List.length_map] using h)
    real := fun P N => (Active.lattice_sign hν (Cloud.pos_map hp P) (Cloud.pos_map hn N)).1 }
  halfPlane := (Active.lattice_halfPlane hν).pullPair p n (fun i _ => hp i) (fun i _ => hn i)
  edge x y P N := Top.Edge.pullPair p n
    (Active.lattice_edge hν (hp x) (hn y) (Cloud.pos_map hp P) (Cloud.pos_map hn N))
  nonneg P N := (Active.lattice_sign hν (Cloud.pos_map hp P) (Cloud.pos_map hn N)).2.1
  vacuum := by simp [lattice, Removal.value]
  remove x P N := by
    have h := Active.lattice_remove hν (hp x) (Cloud.pos_map hp P) (Cloud.pos_map hn N)
    rw [Removal.mark_map] at h
    exact h

theorem table_result (hν : Active ν) (z : UnitFn) (v : ℕ)
    (p n : I → Dose) (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i) :
    Stable.Result (fun P N => table ν z v (P.map p) (N.map n)) := by
  have hc : 0 ≤ fun _ : I => spinUnit z v := fun _ => (spinUnit_pos z v).le
  have h := (Active.lattice_result hν p n hp hn).scale _ _ hc hc
  unfold Stable.scaled at h
  simpa only [table, Stable.scaled, List.map_map, Function.comp_def] using h


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
