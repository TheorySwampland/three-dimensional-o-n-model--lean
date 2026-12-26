module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Cauchy.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Held.Algebra
import MaximalCorrelation.Covariance

/-! Cauchy–Schwarz on the subspace of vectors in a common half-space.
The reflected form can have a nontrivial nullspace. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

variable {ν : State} {i : Fin 3} {k : ℤ} {above : Bool} {U V : Vector}

theorem inner_cauchy (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (hU : held (Ring.side i k above) U) (hV : held (Ring.side i k above) V) :
    inner ν z n i k U V ^ 2 ≤ inner ν z n i k U U * inner ν z n i k V V := by
  apply sq_le_of_quadratic
  intro t
  have he := inner_nonneg hν z n ((hU.smul t).add hV)
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_comm hν z n i k V U] at he
  exact he.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
