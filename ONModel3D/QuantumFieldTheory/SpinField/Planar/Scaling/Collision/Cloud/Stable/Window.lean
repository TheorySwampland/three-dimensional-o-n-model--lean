module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Stable.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge.Positive

/-! Identify the planar coordinate convention with the window table
and obtain the two inequalities for a designated pair from the forward
and reverse estimates on positive spin sums. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Critical MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay
open Replica.Free (Dose)
open Removal (mark mark_cons mark_map)

variable {ν : State} {P N : List Dose} {x y : Dose}

theorem smear_window (w : Dose) (σ : SpinConfiguration 2) :
    smear w σ = Duration.window 0 1 w σ := by
  have he (s : Spin 2) : Charge.coord 0 1 s = (XY.point s : ℂ) := by
    rw [Charge.coord, mul_comm Complex.I]
    rfl
  simp only [smear, ContinuousMap.sum_apply, ContinuousMap.smul_apply, Complex.real_smul,
    Removal.spin, ContinuousMap.coe_mk, Duration.window, Finsupp.sum, he]

theorem lattice_window (ν : State) (P N : List Dose) :
    (lattice ν P N).re = Duration.windowed 0 1 ν P N := by
  unfold lattice Removal.value Duration.windowed
  apply congrArg Complex.re
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Duration.spread, Multiset.map_coe, Multiset.prod_coe, map_list_prod,
    List.map_map, Function.comp_def, smear_window]

theorem lattice_halfPlane (hν : IsFreeBoundaryState betaChi ν) :
    Stable.HalfPlane (fun w => 0 ≤ w) (lattice ν) := by
  refine (Stable.window hν).congr ?_
  intro P N hp hn
  rw [← lattice_window]
  exact (lattice_sign hν hp hn).1.symm

theorem lattice_remove (hν : IsFreeBoundaryState betaChi ν) (hx : 0 ≤ x)
    (hp : Pos P) (hn : Pos N) :
    (lattice ν (x :: P) N).re ≤
      mark (fun y m => (lattice ν [x] [y]).re * (lattice ν P m).re) N := by
  have h := Removal.bound hν (smear_positive hx) (smear_all hp) (smear_all hn)
  rw [Removal.Bound, mark_map] at h
  exact h

theorem lattice_edge (hν : IsFreeBoundaryState betaChi ν) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : Pos P) (hn : Pos N) : Top.Edge (lattice ν) x y P N := by
  have h := lattice_remove hν hy hn (show Pos (x :: P) from List.forall_mem_cons.mpr ⟨hx,hp⟩)
  rw [mark_cons, lattice_comm ν (y :: N), lattice_comm ν [y] [x], lattice_comm ν N P] at h
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hr := Removal.reverse_bound hν (smear_positive hx) (smear_positive hy)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
