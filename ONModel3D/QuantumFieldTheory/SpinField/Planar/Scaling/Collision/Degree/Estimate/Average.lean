module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Basic

/-! At a fixed stage the average over stacks commutes with both
the exterior sampling and the assignment of its legs to copies.
A uniform bound on the sampled terms is preserved by both operations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree

open QFTInfra.Foundation
open Cloud (Stage points Picks Probability)
open Replica.Free (Legs Dose)
open Replica.Probe (assign)

theorem folded_average (D : Evolution.Ensemble) (ν : State) (z : UnitFn) (a : Stage)
    (P N : List (Point 2)) (v : ℝ × ℝ) :
    Odd.exterior (points P a) (points N a) (fun p n =>
      Odd.avg p n (Evolution.value D ν z false 0 v a)) =
      Cloud.sum D (fun S => folded ν z S a P N v) := by
  have hv : Evolution.value D ν z false 0 v a = fun X Y =>
      ∑ S ∈ D.support, D S * Evolution.channel ν z S false 0 v a X Y := rfl
  simp only [hv, Cloud.sum, Odd.avg_sum, Odd.avg_const_mul,
    Odd.exterior_sum, Odd.exterior_const_mul, folded]

theorem folded_bound {P N : List Dose} (hP : Probability P) (hN : Probability N)
    {F G : Legs → Legs → ℝ} {ε : ℝ}
    (h : ∀ p n, Picks P p → Picks N n → ∀ σ τ,
      |F (assign p σ) (assign n τ) - G (assign p σ) (assign n τ)| ≤ ε) :
    |Odd.exterior P N (fun p n => Odd.avg p n F) -
      Odd.exterior P N (fun p n => Odd.avg p n G)| ≤ ε := by
  rw [← Odd.exterior_sub]
  refine Cloud.abs_sample_le_of_forall hP fun p hp =>
    Cloud.abs_sample_le_of_forall hN fun n hn => ?_
  dsimp only
  rw [← Odd.avg_sub]
  exact Odd.abs_avg_le_of_forall (h p n hp hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree
