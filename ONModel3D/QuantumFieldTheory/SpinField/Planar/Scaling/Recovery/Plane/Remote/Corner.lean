module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner

/-! The two-scale angular information estimate with a fixed physical
multiplier on the size of the local observable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Remote

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Arm.Opening.Guard (Flat corner)
open Stress.Fixed.Construction.Displacement
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- A truncation can be chosen uniformly over every finite distant
record and every finite retained planar record. -/
theorem eventually_cmi (hν : IsFreeBoundaryState betaChi ν) {N : ℕ} (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, N ≤ M ∧ ∀ᶠ r : ℕ in atTop, ∀ (o : Site) (J P Q : Finset Site),
      Flat J → P ⊆ move o (box (N*r)) → Disjoint Q (move o (box (M*r))) →
        Report.Layer.cmi ν J P Q ≤ ε := by
  obtain ⟨m,hm⟩ := corner hν ε hε
  let M := max N (m*N)
  refine ⟨M,le_max_left _ _,?_⟩
  have ht : Tendsto (fun r : ℕ => N*r) atTop atTop :=
    tendsto_id.const_mul_atTop' (show 0 < N from hN)
  filter_upwards [ht.eventually hm] with r hr o J P Q hj hp hq
  exact hr o J P Q hj hp (hq.mono_right (Scaling.Equator.Arm.Opening.Guard.Corner.cube_le (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right r (le_max_right N (m*N)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Remote
end
