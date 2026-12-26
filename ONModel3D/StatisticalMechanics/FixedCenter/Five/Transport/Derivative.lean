module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Endpoint
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Matrix coordinates for the Fréchet derivative and its inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open Matrix
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T U : (ι → ℝ) → ι → ℝ}
  {x : ι → ℝ} {M N : Matrix ι ι ℝ}
local notation "E" => (ι → ℝ)

/-- The endomorphism represented by a matrix in the coordinate basis. -/
def linear (M : Matrix ι ι ℝ) : E →L[ℝ] E := M.toLin'.toContinuousLinearMap

theorem linear_apply (M : Matrix ι ι ℝ) (x : E) : linear M x = M *ᵥ x := rfl

@[simp]
theorem det_linear (M : Matrix ι ι ℝ) : (linear M).det = M.det := LinearMap.det_toLin' M

@[simp]
theorem linear_one : linear (1 : Matrix ι ι ℝ) = ContinuousLinearMap.id ℝ E := by
  ext x i
  simp [linear_apply]

theorem linear_mul (M N : Matrix ι ι ℝ) : linear (M * N) = (linear M).comp (linear N) := by
  ext x i
  simp [linear_apply, mulVec_mulVec]

theorem linear_jac (T : E → E) (x : E) : linear (jac T x) = fderiv ℝ T x := by
  ext y i
  exact congrFun (LinearMap.toMatrix'_mulVec (fderiv ℝ T x).toLinearMap y) i

theorem jac_mulVec (T : E → E) (x y : E) : jac T x *ᵥ y = fderiv ℝ T x y :=
  LinearMap.toMatrix'_mulVec (fderiv ℝ T x).toLinearMap y

theorem hasFDerivAt_jac (h : DifferentiableAt ℝ T x) : HasFDerivAt T (linear (jac T x)) x :=
  (linear_jac T x).symm ▸ h.hasFDerivAt

theorem jac_eq_of_hasFDerivAt (h : HasFDerivAt T (linear M) x) : jac T x = M := by
  ext i j
  rw [jac_apply, h.fderiv, linear_apply, mulVec_single_one]
  rfl

theorem det_jac (T : E → E) (x : E) : (jac T x).det = (fderiv ℝ T x).det := by
  rw [← linear_jac T x, det_linear]

theorem derivative_inverse (hu : ContinuousAt U x) (ht : HasFDerivAt T (linear M) (U x))
    (hM : IsUnit M.det) (he : T ∘ U =ᶠ[𝓝 x] id) :
    HasFDerivAt U (linear M⁻¹) x := by
  have hleft : Function.LeftInverse (linear M⁻¹) (linear M) := by
    intro v
    rw [linear_apply, linear_apply, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  exact ht.of_comp_of_leftInverse hu (hasFDerivAt_id x) he hleft

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
