module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Basis

/-! Truncating the magnetic radial flow on a finite band. The
error estimate is in the Hilbert norm before any spectator pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t s p : ℝ}
    {E : Submodule ℝ (Space G Δ)} {x : Space G Δ}

namespace Modes
variable (b : Modes G Δ p)

def component (x : Space G Δ) (i : Index G Δ p) : Space G Δ :=
  ⟪(b.basis i).val, x⟫ • (b.basis i).val

theorem component_flow (ht : UnitRadius t) (x : Space G Δ) (i : Index G Δ p) :
    flow G Δ t (b.component x i) = t ^ b.degree i • b.component x i := by
  rw [component, map_smul, b.law i t ht, smul_comm]

theorem residual (x : Space G Δ) :
    (x - ∑ i, b.component x i) ∈ (Band G Δ p)ᗮ ∧
      ‖x - ∑ i, b.component x i‖ ≤ ‖x‖ := by
  let : FiniteDimensional ℝ (Band G Δ p) :=
    Module.Finite.of_basis b.basis.toBasis
  let : CompleteSpace (Band G Δ p) := FiniteDimensional.completeSpace ℝ _
  have he : (Band G Δ p).starProjection x = ∑ i, b.component x i := by
    have h := congrArg (Band G Δ p).subtype (b.basis.orthogonalProjectionOnto_apply_eq_sum x)
    rw [map_sum] at h
    exact h
  rw [← he]
  refine ⟨(Band G Δ p).sub_starProjection_mem_orthogonal x, ?_⟩
  rw [← (Band G Δ p).starProjection_orthogonal_val]
  exact (Band G Δ p)ᗮ.norm_orthogonalProjectionOnto_apply_le x

theorem truncate (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) (ht : UnitRadius t) (x : Space G Δ) :
    ‖flow G Δ t x - ∑ i, t ^ b.degree i • b.component x i‖ ≤ t ^ p * ‖x‖ := by
  have h := (orthogonal_decay hc hb hp ht (b.residual x).1).trans
    (mul_le_mul_of_nonneg_left (b.residual x).2 (Real.rpow_nonneg ht.1.le p))
  simp only [map_sub, map_sum, b.component_flow ht] at h
  exact h

end Modes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
