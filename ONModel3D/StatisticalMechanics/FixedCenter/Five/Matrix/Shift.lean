module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Remainder
import Mathlib.Tactic

/-! Coordinate form of the perturbation used in the change of variables formula. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Filter Real
open scoped Topology NNReal

variable {ι : Type*} [Fintype ι] {u : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
variable {L : Matrix ι ι ℝ} {q C r : ℝ}

/-- A signed step along the mixed velocity. -/
def shift (L : Matrix ι ι ℝ) (u : (ι → ℝ) → ι → ℝ) (r : ℝ) (x : ι → ℝ) : ι → ℝ :=
  x + r • (L *ᵥ u x)

theorem Dissipative.injective_shift (hL : Dissipative L q)
    (hu : UpperField (fun x => r • u x) C) (hC : C < q) : Function.Injective (shift L u r) := by
  unfold shift
  simpa only [Matrix.mulVec_smul] using hL.injective hu hC

theorem UpperField.upper_of_hasFDerivAt (hu : UpperField u C)
    {D : (ι → ℝ) →L[ℝ] ι → ℝ} (hd : HasFDerivAt u D x) (v : ι → ℝ) :
    v ⬝ᵥ D v ≤ C * (v ⬝ᵥ v) := by
  have ht := hd.lim v (c := fun t : ℝ => t) (l := atTop) tendsto_norm_atTop_atTop
  have hc : Continuous (fun y : ι → ℝ => v ⬝ᵥ y) := by
    simp only [dotProduct]
    fun_prop
  apply le_of_tendsto (hc.continuousAt.tendsto.comp ht)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t h
  have h' := hu (x + t⁻¹ • v) x
  simp only [add_sub_cancel_left, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h'
  change v ⬝ᵥ (t • (u (x + t⁻¹ • v) - u x)) ≤ C * (v ⬝ᵥ v)
  rw [dotProduct_smul, smul_eq_mul]
  field_simp at h'
  simpa only [one_div] using h'

variable [DecidableEq ι]

/-- Continuous linear map of a matrix on a real coordinate table. -/
def lin (J : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] ι → ℝ := J.toLin'.toContinuousLinearMap

@[simp] theorem lin_apply (J : Matrix ι ι ℝ) (v : ι → ℝ) : lin J v = J *ᵥ v := rfl

@[simp] theorem lin_det (J : Matrix ι ι ℝ) : (lin J).det = J.det := by
  rw [lin, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin']

/-- The coordinate Jacobian matrix of a velocity field. -/
def jacobian (u : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ u x).toLinearMap

@[simp] theorem jacobian_mulVec (u : (ι → ℝ) → ι → ℝ) (x v : ι → ℝ) :
    jacobian u x *ᵥ v = fderiv ℝ u x v :=
  LinearMap.toMatrix'_mulVec _ _

theorem hasFDerivAt_jacobian (hd : DifferentiableAt ℝ u x) :
    HasFDerivAt u (lin (jacobian u x)) x := by
  apply hd.hasFDerivAt.congr_fderiv
  exact ContinuousLinearMap.ext fun v => (jacobian_mulVec u x v).symm

theorem UpperField.upper_jacobian (hu : UpperField u C) (hd : DifferentiableAt ℝ u x) :
    Upper (jacobian u x) C :=
  fun v => hu.upper_of_hasFDerivAt (hasFDerivAt_jacobian hd) v

theorem UpperField.upper_smul_jacobian (hu : UpperField (fun x => r • u x) C)
    (hd : DifferentiableAt ℝ u x) : Upper (r • jacobian u x) C := by
  intro v
  rw [Matrix.smul_mulVec]
  exact hu.upper_of_hasFDerivAt ((hasFDerivAt_jacobian hd).const_smul r) v

theorem hasFDerivAt_shift (L : Matrix ι ι ℝ) (r : ℝ) {J : Matrix ι ι ℝ}
    (hd : HasFDerivAt u (lin J) x) :
    HasFDerivAt (shift L u r) (lin (1 + r • (L * J))) x := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).add (((lin L).hasFDerivAt.comp x hd).const_smul r)
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

theorem det_fderiv_shift (L : Matrix ι ι ℝ) (r : ℝ) (hd : DifferentiableAt ℝ u x) :
    (fderiv ℝ (shift L u r) x).det = (1 + r • (L * jacobian u x)).det := by
  rw [(hasFDerivAt_shift L r (hasFDerivAt_jacobian hd)).fderiv, lin_det]

theorem lipschitzWith_shift (L : Matrix ι ι ℝ) (r : ℝ) {K : ℝ≥0} (hu : LipschitzWith K u) :
    LipschitzWith (1 + ‖r • lin L‖₊ * K) (shift L u r) :=
  LipschitzWith.id.add ((r • lin L).lipschitzWith.comp hu)

theorem Dissipative.log_det_shift (hL : Dissipative L q)
    (hu : UpperField (fun x => r • u x) C) (hC0 : 0 ≤ C) (hC : C + 1 ≤ q)
    (hd : DifferentiableAt ℝ u x) :
    0 < (fderiv ℝ (shift L u r) x).det ∧
      |log (fderiv ℝ (shift L u r) x).det - r * trace (L * jacobian u x)| ≤
        r ^ 2 * hsSq (jacobian u x) := by
  rw [det_fderiv_shift L r hd]
  exact hL.log_det_smul (hu.upper_smul_jacobian hd) hC0 hC

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
