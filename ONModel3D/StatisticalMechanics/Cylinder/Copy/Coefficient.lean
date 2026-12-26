module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Projector
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! Fourier extraction of traces by the same translation projectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open LinearMap (trace)

variable {L : ℕ+}

def coeff (k : Square L) (f : Square L → ℂ) : ℂ :=
  (Fintype.card (Square L) : ℂ)⁻¹ * ∑ y, phase k (-y) * f y

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (U : Square L → Module.End ℂ M)

theorem coeff_trace (k : Square L) :
    coeff k (fun y => trace ℂ M (U y)) = trace ℂ M (pick U k) := by
  simp only [coeff,pick,map_smul,map_sum,smul_eq_mul]

theorem coeff_trace_mul (k : Square L) (A : Module.End ℂ M) :
    coeff k (fun y => trace ℂ M (A * U y)) = trace ℂ M (A * pick U k) := by
  simp only [coeff,pick,mul_smul_comm,Finset.mul_sum,map_smul,map_sum,smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
