module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Glue
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Scale
import Mathlib.Data.Matrix.PEquiv

/-! # Open paths in moving time coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open Matrix
open NonGaussian (betaChi)
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

variable (n : ℕ) (m b : ℕ+)

/-- The matrix implementing a transverse change of origin. -/
def driftPerm (k : ℤ) : Matrix (Flat.Layer n m b) (Flat.Layer n m b) ℂ :=
  (drift n m b k).symm.toPEquiv.toMatrix

theorem driftPerm_apply (k : ℤ) (x y : Flat.Layer n m b) :
    driftPerm n m b k x y = if x = drift n m b k y then 1 else 0 := by
  by_cases h : x = drift n m b k y
  · subst x
    simp [driftPerm]
  · have h' : (drift n m b k).symm x ≠ y := by
      intro he
      exact h (((drift n m b k).symm_apply_eq.mp he))
    simp [driftPerm, h, h']

theorem mul_driftPerm_apply (A : Matrix (Flat.Layer n m b) (Flat.Layer n m b) ℂ)
    (k : ℤ) (x y : Flat.Layer n m b) :
    (A * driftPerm n m b k) x y = A x (drift n m b k y) := by
  rw [driftPerm, PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem driftPerm_add (j k : ℤ) :
    driftPerm n m b (j+k) = driftPerm n m b j * driftPerm n m b k := by
  ext x y
  rw [mul_driftPerm_apply, driftPerm_apply, driftPerm_apply, drift_add]

@[simp] theorem driftPerm_zero : driftPerm n m b 0 = 1 := by
  ext x y
  rw [driftPerm_apply, drift_zero, Matrix.one_apply]

theorem driftPerm_star (k : ℤ) : star (driftPerm n m b k) = driftPerm n m b (-k) := by
  ext x y
  change star (driftPerm n m b k y x) = driftPerm n m b (-k) x y
  rw [driftPerm_apply, driftPerm_apply, ← drift_symm]
  have h : y = drift n m b k x ↔ x = (drift n m b k).symm y :=
    eq_comm.trans (drift n m b k).eq_symm_apply.symm
  simp only [h]
  split <;> simp

theorem driftPerm_unitary (k : ℤ) :
    driftPerm n m b k ∈ unitary (Matrix (Flat.Layer n m b) (Flat.Layer n m b) ℂ) := by
  rw [Unitary.mem_iff, driftPerm_star, ← driftPerm_add, ← driftPerm_add,
    neg_add_cancel, add_neg_cancel, driftPerm_zero]
  exact ⟨rfl,rfl⟩

/-- Moving each layer back to its fixed origin changes the observable
and leaves a unitary permutation at the final endpoint. -/
theorem drifting_openPath (h : ℕ) (f : (Fin (h+1) → Flat.Layer n m b) → ℂ) :
    Chess.openPath (drifting n m b) h f =
      Chess.openPath (Flat.layer n m b) h (fun z => f (fun i => drift n m b (-(i.val : ℤ)) (z i))) *
        driftPerm n m b (h : ℤ) := by
  ext x y
  rw [mul_driftPerm_apply, Chess.openPath_apply, Chess.openPath_apply]
  let e : (Fin (h+1) → Flat.Layer n m b) ≃ (Fin (h+1) → Flat.Layer n m b) :=
    Equiv.piCongrRight fun i => drift n m b (i.val : ℤ)
  refine Fintype.sum_equiv e _ _ fun p => ?_
  have hr : p (Fin.last h) = y ↔
      drift n m b (h : ℤ) (p (Fin.last h)) = drift n m b (h : ℤ) y :=
    (drift n m b (h : ℤ)).injective.eq_iff.symm
  simp only [e, Equiv.piCongrRight_apply, Pi.map_apply, Fin.val_zero, Nat.cast_zero, drift_zero,
    Fin.val_last, ← hr, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ, ← drifting_step,
    drift_add, neg_add_cancel]

theorem drifting_open_norm (h : ℕ) (f : (Fin (h+1) → Flat.Layer n m b) → ℂ) :
    ‖Chess.openPath (drifting n m b) h f‖ =
      ‖Chess.openPath (Flat.layer n m b) h (fun z => f (fun i => drift n m b (-(i.val : ℤ)) (z i)))‖ := by
  rw [drifting_openPath]
  exact CStarRing.norm_mul_mem_unitary _ (driftPerm_unitary n m b (h : ℤ))

theorem drifting_power (r : ℕ) :
    drifting n m b ^ r = Flat.layer n m b ^ r * driftPerm n m b (r : ℤ) := by
  have hK (x y : Flat.Layer n m b) : Flat.layer n m b x y ≠ 0 :=
    Kernel.complexTransfer_ne_zero betaChi (Angular.canonical n) _ _ x y
  have hQ (x y : Flat.Layer n m b) : drifting n m b x y ≠ 0 :=
    hK x (drift n m b 1 y)
  rw [← Chess.openPath_blank (drifting n m b) r hQ, drifting_openPath]
  change Chess.openPath (Flat.layer n m b) r (fun _ => 1) * driftPerm n m b (r : ℤ) = _
  rw [Chess.openPath_blank _ _ hK]

private theorem trace_pow_mul_norm_le {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} (hA : A.PosSemidef) (r : ℕ) (X : Matrix J J ℂ) :
    ‖(A^r * X).trace‖ ≤ (A^r).trace.re * ‖X‖ := by
  let E := EuclideanSpace ℂ J
  let T := toEuclideanCLM (n := J) (𝕜 := ℂ)
  let B := T A
  let Y := T X
  have hp : B.IsPositive := by
    rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, coe_toEuclideanCLM_eq_toEuclideanLin,
      isPositive_toEuclideanLin_iff]
    exact hA
  let e := hp.toLinearMap.isSymmetric.eigenvectorBasis rfl
  let a := hp.toLinearMap.isSymmetric.eigenvalues rfl
  have htrace (Z : E →L[ℂ] E) :
      LinearMap.trace ℂ E Z.toLinearMap = ∑ j, e.repr (Z (e j)) j := by
    rw [LinearMap.trace_eq_matrix_trace ℂ e.toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, e.coe_toBasis,
      e.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe]
  rw [← trace_euclidean (A^r * X), map_mul, map_pow, htrace, ← trace_euclidean (A^r), map_pow]
  change ‖∑ j, e.repr ((B^r * Y) (e j)) j‖ ≤
    (LinearMap.trace ℂ E (B^r).toLinearMap).re * ‖Y‖
  rw [trace_pow_re B hp, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  change ‖e.repr ((B^r) (Y (e j))) j‖ ≤ a j ^ r * ‖Y‖
  rw [pow_coord B hp, norm_mul, norm_pow]
  have haj : 0 ≤ a j := hp.toLinearMap.nonneg_eigenvalues rfl j
  rw [Complex.norm_of_nonneg haj]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg haj r)
  calc
    ‖e.repr (Y (e j)) j‖ ≤ ‖e j‖ * ‖Y (e j)‖ := by
      rw [e.repr_apply_apply]
      exact norm_inner_le_norm _ _
    _ ≤ ‖Y‖ := by simpa only [e.norm_eq_one, one_mul, mul_one] using Y.le_opNorm (e j)

theorem drifting_power_trace (r : ℕ) (Z : Matrix (Flat.Layer n m b) (Flat.Layer n m b) ℂ) :
    ‖(drifting n m b ^ r * Z).trace‖ ≤ (Flat.layer n m b ^ r).trace.re * ‖Z‖ := by
  rw [drifting_power, mul_assoc]
  calc
    _ ≤ (Flat.layer n m b ^ r).trace.re * ‖driftPerm n m b (r : ℤ) * Z‖ :=
      trace_pow_mul_norm_le (Flat.layer_pos n m b) r _
    _ = _ := by rw [CStarRing.norm_mem_unitary_mul Z (driftPerm_unitary n m b (r : ℤ))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
