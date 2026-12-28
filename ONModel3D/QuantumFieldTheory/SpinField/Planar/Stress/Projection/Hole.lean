module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Hole.Expectation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Hole.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated

/-!
# Two-block angular bound

The local wall comparison controls each tilted block separately. In the
original infinite state, maximal correlation bounds the angular oscillation
of their product about a constant. A single auxiliary angle converts the
normalized first harmonic to a ferromagnetic character. Reducing the
ambient free volume can only decrease this character.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B D Ω : Finset Site}
    {s r : ℕ} {x y : Site} {C t : ℝ}

theorem joint_bound_of_cost (hν : IsFreeBoundaryState betaChi ν)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r →
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C) :
    ∃ C : ℝ, 0 < C ∧ JointBound C := by
  obtain ⟨C, hC, hc⟩ := hc
  refine ⟨3000 * C^2, by positivity, ?_⟩
  intro t ht D B A hB hA x y s r hs hr hb ha hd
  obtain ⟨L, hL, hh⟩ := moment_close hν ht hC hc hs hr hb ha hd
  have hp : 0 ≤ scale C s r x y := by unfold scale; positivity
  have hu := harmonic_bound (moment_continuous ν t B A) (fun u => (moment_pos _ _ _ _ u).le)
    hL hp hh
  have he := (ghost_le hν ht hB hA).trans ((div_le_iff₀ (integral_moment_pos ν t B A)).mpr hu)
  rw [ghost_eq, div_le_iff₀ (integral_joint_pos t D B A)] at he
  exact he.trans_eq (by unfold scale; ring)

theorem joint_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ JointBound C := by
  obtain ⟨C, _, h⟩ := Angle.uniformCross_inner_all ht
  exact joint_bound_of_cost hν ⟨Real.exp (2*C), Real.exp_pos _, fun r hr =>
    (h r hr).cost (cube_disjoint hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
