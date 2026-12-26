module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel.Word

/-! Expand the short windows of the four readings into independently
weighted atoms. The contact reading exchanges its last two legs by
permutation, while the crossing uses reflection through the common wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Cloud (Stage spot atom sum)
open Replica.Free (Dose)
open Pole (tip)

variable (ν : State) (z : UnitFn) (c : ℝ) (a : Stage)

theorem ref_sum (v : Dose) : ref ν z a v = sum v (fun i => ref ν z a (atom i)) :=
  table_sum ν z a.2 [spot 0 a, spot 0 a] [spot tip a] v

theorem single_sum (v : Dose) :
    single ν z c a v = sum v (fun i => single ν z c a (atom i)) :=
  one_sum_right ν z a.2 0 ((wall c).height a.2) [spot 0 a] [] [spot 0 a, spot 0 a] [] v

theorem cross_sum (u v : Dose) :
    cross ν z c a u v = sum u (fun i => sum v (fun j => cross ν z c a (atom i) (atom j))) :=
  one_sum ν z a.2 0 ((wall c).height a.2) [spot 0 a, spot 0 a] [] [spot 0 a, spot 0 a] [] u v

theorem contact_swap (u v : Dose) : contact ν z a u v = contact ν z a v u :=
  congrArg Complex.re (Cloud.table_perm ν z a.2 (List.Perm.refl _) (List.Perm.swap u v []))

theorem contact_sum (u v : Dose) :
    contact ν z a u v = sum u (fun i => sum v (fun j => contact ν z a (atom i) (atom j))) := by
  rw [contact_swap ν z a u v]
  refine (table_sum ν z a.2 [spot 0 a, spot 0 a] [v] u).trans (congrArg (sum u) ?_)
  funext i
  exact (contact_swap ν z a v (atom i)).trans (table_sum ν z a.2 [spot 0 a, spot 0 a] [atom i] v)

variable {ν z} {Δ : ℝ} {u v : Dose}

theorem cross_comm_at (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (z : UnitFn)
    (c : ℝ) (a : Stage) (u v : Dose) :
    cross ν z c a u v = cross ν z c a v u :=
  one_comm hν z a.2 0 ((wall c).height a.2) [spot 0 a, spot 0 a] [u] [spot 0 a, spot 0 a] [v]

theorem cross_comm (h : Regular ν z Δ) (c : ℝ) (a : Stage) (_hu : 0 ≤ u) (_hv : 0 ≤ v) :
    cross ν z c a u v = cross ν z c a v u :=
  cross_comm_at h.free z c a u v

theorem contact_comm (_h : Regular ν z Δ) (a : Stage) (_hu : 0 ≤ u) (_hv : 0 ≤ v) :
    contact ν z a u v = contact ν z a v u :=
  contact_swap ν z a u v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
