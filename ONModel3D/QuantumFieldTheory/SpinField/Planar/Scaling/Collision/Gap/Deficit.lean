module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Expand
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel.Word
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateSign
import MaximalCorrelation.Covariance

/-! A repeated signed window identifies the magnetic four-point deficit
with twice the graph deficit in the fourth power of the spin unit.
Polarization keeps both opposite windows fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open NonGaussian StatisticalMechanics.PhaseDiagram.Decay
open Replica.Free (Dose)
open Collision.Ring (spinUnit spinUnit_pos)
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

variable {ν : State} {X U V Y : Dose}

theorem edge_comm (ν : State) (z : UnitFn) (n : ℕ) (X Y : Dose) :
    edge ν z n X Y = edge ν z n Y X :=
  Cloud.table_comm_re ν z n [X] [Y]

theorem edge_nonneg (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ edge ν z n X Y :=
  (Descent.side_result hν z n hx hy hy hx).nonneg [true] [true]

theorem deficit_nonneg (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (hx : 0 ≤ X) (hu : 0 ≤ U) (hv : 0 ≤ V) (hy : 0 ≤ Y) :
    0 ≤ deficit ν z n X U V Y := by
  have h := (Descent.side_result hν z n hx hy hv hu).remove true [false] [true,false]
  rw [Removal.mark_cons, Removal.mark_cons] at h
  simp only [Removal.mark, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  exact sub_nonneg.mpr h

theorem deficit_le (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : 0 ≤ Y) :
    deficit ν z n X X V Y ≤ 2 * edge ν z n X V * edge ν z n X Y := by
  have h := (Descent.side_result hν z n hx hy hv hx).nonneg [true,true] [true,false]
  rw [deficit]
  refine (sub_le_self _ h).trans_eq ?_
  ring

private theorem diagonal (ν : State) (z : UnitFn) (n : ℕ) (X V Y : Dose) :
    deficit ν z n X X V Y =
      2 * spinUnit z n ^ 4 * Graph.State.deficit 0 1 ν X V Y := by
  have ht (A : Dose) : (Cloud.lattice ν [X] [A]).re = Graph.State.two 0 1 ν X A :=
    Cloud.lattice_window ν [X] [A]
  have hw : (Cloud.lattice ν [X,X] [V,Y]).re = Duration.windowed 0 1 ν {X,X} {V,Y} :=
    Cloud.lattice_window ν [X,X] [V,Y]
  simp only [deficit, edge, Cloud.table_re, List.length_cons, List.length_nil, ht, hw,
    Graph.State.deficit]
  ring

theorem deficit_self_nonneg (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (X : Dose) (hv : 0 ≤ V) (hy : 0 ≤ Y) : 0 ≤ deficit ν z n X X V Y := by
  rw [diagonal]
  exact mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (spinUnit_pos z n).le _))
    (Graph.State.deficit_nonneg (NonGaussian.Threshold.state_of_free hν) (by decide) X hv hy)

theorem deficit_comm_left (ν : State) (z : UnitFn) (n : ℕ) (X U V Y : Dose) :
    deficit ν z n X U V Y = deficit ν z n U X V Y := by
  rw [deficit, deficit, Cloud.table_perm ν z n (List.Perm.swap U X []) (List.Perm.refl [V,Y])]
  ring

private theorem table_blend (ν : State) (z : UnitFn) (n : ℕ) (X U : Dose) (t : ℝ)
    (P N : List Dose) :
    (Cloud.table ν z n ((t • X + U)::P) N).re =
      t * (Cloud.table ν z n (X::P) N).re + (Cloud.table ν z n (U::P) N).re := by
  simp only [Cloud.table_sample, Cloud.sample, Cloud.sum_add, Cloud.sum_smul]

private theorem deficit_blend (ν : State) (z : UnitFn) (n : ℕ) (X U W V Y : Dose) (t : ℝ) :
    deficit ν z n (t • X + U) W V Y =
      t * deficit ν z n X W V Y + deficit ν z n U W V Y := by
  simp only [deficit, edge, table_blend]
  ring

/-- The two same-sign windows may be signed, with arbitrary overlap. -/
theorem deficit_sq (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (X U : Dose) (hv : 0 ≤ V) (hy : 0 ≤ Y) :
    deficit ν z n X U V Y ^ 2 ≤ deficit ν z n X X V Y * deficit ν z n U U V Y := by
  apply sq_le_of_quadratic
  intro t
  have h := deficit_self_nonneg hν z n (t • X + U) hv hy
  rw [deficit_blend, deficit_comm_left ν z n X (t • X + U),
    deficit_comm_left ν z n U (t • X + U), deficit_blend, deficit_blend,
    deficit_comm_left ν z n U X] at h
  exact h.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
