module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Limit

/-! Convergence of all entries on one common mesh. Only separated
positions are used for the limiting inequalities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling Scaling.Collision Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

theorem limit (h : Quad.Data ν S z μ Δ α) {P N : List (Point 2)} (hi : (P ++ N).Nodup) :
    Tendsto (fun k => read ν z k P N) atTop (𝓝 (physical ν z P N)) := by
  rw [physical, Cloud.joint_of_nodup h.toInput h.grid hi]
  exact Spot.tendsto_list_read h.toInput hi (tendsto_add_atTop_nat 3)
    (x := Quad.site) (fun y _ => Quad.site_tendsto y)

theorem g_limit (h : Quad.Data ν S z μ Δ α) {x y : Point 2} (hi : x ≠ y) :
    Tendsto (fun k => g (read ν z k) x y) atTop (𝓝 (g (physical ν z) x y)) :=
  limit h (P := [x]) (N := [y]) (by simp [hi])

theorem f_limit (h : Quad.Data ν S z μ Δ α) {P Q : Point 2 × Point 2}
    (hi : [P.1,P.2,Q.1,Q.2].Nodup) :
    Tendsto (fun k => f (read ν z k) P Q) atTop (𝓝 (f (physical ν z) P Q)) :=
  limit h (P := [P.1,P.2]) (N := [Q.1,Q.2]) hi

theorem j_limit (h : Quad.Data ν S z μ Δ α) {P : Point 2 × Point 2} {s : Point 2}
    {Q : Point 2 × Point 2} {t : Point 2} (hi : [P.1,P.2,s,Q.1,Q.2,t].Nodup) :
    Tendsto (fun k => j (read ν z k) P s Q t) atTop (𝓝 (j (physical ν z) P s Q t)) :=
  limit h (P := [P.1,P.2,s]) (N := [Q.1,Q.2,t]) hi

theorem b_limit (h : Quad.Data ν S z μ Δ α) {P Q T U : Point 2 × Point 2}
    (hi : Distinct P Q T U) :
    Tendsto (fun k => b (read ν z k) P Q T U) atTop (𝓝 (b (physical ν z) P Q T U)) :=
  limit h (P := [P.1,P.2,Q.1,Q.2]) (N := [T.1,T.2,U.1,U.2]) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
