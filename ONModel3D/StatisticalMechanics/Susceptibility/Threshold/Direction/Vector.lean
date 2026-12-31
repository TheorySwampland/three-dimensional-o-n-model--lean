module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Calibration
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Residual

/-! Pair the odd vector at the first leg with the second normalized
magnetic spin. Both ordinary expectation and remote response see
exactly the same lattice reading, including its factor of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open PhaseDiagram Synchronous
open Determinant (Frame)

def magnetic (D : Frame) (x : Point) (k : Fin 2) : Reading :=
  ⟨fun σ => (σ (D.site x)).val k / D.a, by fun_prop⟩

theorem magnetic_sum (D : Frame) (x z : Point) :
    ∑ k, magnetic D x k * magnetic D z k = D.W x z := by
  ext σ
  simp only [Frame.W, ContinuousMap.sum_apply, ContinuousMap.mul_apply, magnetic,
    ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, dipole_apply,
    PiLp.inner_apply, Real.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- The components of the inner vector after multiplying by
`a_s / (r * a_N)`. The scale `a_s` cancels in the two summands. -/
def innerVector (D : Frame) (x v : Point) (r a c : ℝ) (k : Fin 2) : Reading :=
  (2 * r * a)⁻¹ • ((D.X (x + v) - D.X (x - v)) * magnetic D x k) -
    (c / (2 * r)) • (magnetic D (x + v) k - magnetic D (x - v) k)

theorem innerVector_sum (D : Frame) (x z v : Point) (r a c : ℝ) :
    ∑ k, innerVector D x v r a c k * magnetic D z k =
      (2 * r * a)⁻¹ • ((D.X (x + v) - D.X (x - v)) * D.W x z) -
        (c / (2 * r)) • (D.W (x + v) z - D.W (x - v) z) := by
  simp only [innerVector, sub_mul, smul_mul_assoc, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.smul_sum, ← Finset.mul_sum, magnetic_sum]

/-- Identify the two paired, signed differences before either limit. -/
theorem read_innerVector (D : Frame) (L : Reading →ₗ[ℝ] ℝ) (x z v : Point) (r a c : ℝ) :
    ∑ k, L (innerVector D x v r a c k * magnetic D z k) =
      residual (fun u w => L (D.W u w)) (fun y u w => L (D.X y * D.W u w))
        x z v r a c := by
  rw [← map_sum, innerVector_sum]
  simp only [sub_mul, map_sub, map_smul, smul_eq_mul, residual, div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
