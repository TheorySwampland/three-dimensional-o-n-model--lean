module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Value and derivative coordinates for `height/normal.md` (1). The
same two coefficients generate a displacement and a Jacobian entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

abbrev Table := Fin 3 → Fin 3 → ℝ

/-- Multiplication by a three by three matrix. -/
def matrix (A : Table) : Space →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j, A i j • EuclideanSpace.proj j)

theorem matrix_apply (A : Table) (v : Space) (i : Fin 3) :
    matrix A v i = ∑ j, A i j * v j := by
  change (∑ j, A i j • EuclideanSpace.proj j : Space →L[ℝ] ℝ) v = _
  rw [sum_apply]
  rfl

theorem matrix_sub (A B : Table) : matrix (A - B) = matrix A - matrix B := by
  ext v i
  simp only [matrix_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    sub_apply, PiLp.sub_apply]

theorem continuous_matrix : Continuous matrix := by
  let L : Table →ₗ[ℝ] (Space →L[ℝ] Space) :=
    { toFun := matrix
      map_add' := by
        intro A B
        ext v i
        simp only [matrix_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib,
          add_apply, PiLp.add_apply]
      map_smul' := by
        intro r A
        ext v i
        simp only [matrix_apply, Pi.smul_apply, RingHom.id_apply,
          smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  exact L.continuous_of_finiteDimensional

theorem norm_matrix_le {A : Table} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i j, |A i j| ≤ r) :
    ‖matrix A‖ ≤ 6 * r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [show 6 * r * ‖v‖ = 2 * (3 * (r * ‖v‖)) by ring]
  refine norm_le_of_coord (by positivity) fun i => ?_
  rw [matrix_apply]
  calc
    _ ≤ ∑ _j : Fin 3, r * ‖v‖ := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (h i j) (abs_coord_le v j) (abs_nonneg _) hr)
    _ = _ := by simp

def slope (a : Entry × Entry) (t : ℝ) : ℝ :=
  a.1.val * Real.cos t - a.2.val * Real.sin t

def slopes (c : Coeff) (x : Space) : Table := fun i j => slope (c i j) (x j)

theorem hasDerivAt_term (a : Entry × Entry) (t : ℝ) : HasDerivAt (term a) (slope a t) t := by
  simpa only [term, slope, mul_neg, sub_eq_add_neg] using!
    ((Real.hasDerivAt_sin t).const_mul a.1.val).add ((Real.hasDerivAt_cos t).const_mul a.2.val)

theorem abs_slope_le (a : Entry × Entry) (t : ℝ) : |slope a t| ≤ 2 := by
  refine (abs_sub _ _).trans ?_
  have hs := (abs_entry_mul_le a.1 _).trans (Real.abs_cos_le_one t)
  have hc := (abs_entry_mul_le a.2 _).trans (Real.abs_sin_le_one t)
  exact (add_le_add hs hc).trans_eq one_add_one_eq_two

theorem abs_slope_sub_le (a : Entry × Entry) (t u : ℝ) :
    |slope a t - slope a u| ≤ 2 * |t - u| := by
  rw [slope, slope, sub_sub_sub_comm, ← mul_sub, ← mul_sub, two_mul]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_entry_mul_le a.1 _).trans (Real.abs_cos_sub_cos_le _ _))
    ((abs_entry_mul_le a.2 _).trans (Real.abs_sin_sub_sin_le _ _)))

theorem hasFDerivAt_field (c : Coeff) (x : Space) :
    HasFDerivAt (field c) (matrix (slopes c x)) x := by
  refine (PiLp.hasFDerivAt_toLp 2 _).comp x ?_
  apply hasFDerivAt_pi.mpr
  intro i
  apply HasFDerivAt.fun_sum
  intro j _
  exact (hasDerivAt_term (c i j) (x j)).comp_hasFDerivAt (f := fun y : Space => y j) x
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j)

theorem fderiv_field (c : Coeff) (x : Space) :
    fderiv ℝ (field c) x = matrix (slopes c x) := (hasFDerivAt_field c x).fderiv

theorem continuous_fderiv_field :
    Continuous fun p : Coeff × Space => fderiv ℝ (field p.1) p.2 := by
  simp only [fderiv_field]
  refine continuous_matrix.comp ?_
  unfold slopes slope
  fun_prop

theorem norm_fderiv_field_le (c : Coeff) (x : Space) : ‖fderiv ℝ (field c) x‖ ≤ 12 := by
  rw [fderiv_field]
  exact (norm_matrix_le (by norm_num : (0 : ℝ) ≤ 2)
    (A := slopes c x) (fun _ _ => abs_slope_le _ _)).trans_eq (by norm_num)

theorem norm_fderiv_field_sub_le (c : Coeff) (x y : Space) :
    ‖fderiv ℝ (field c) x - fderiv ℝ (field c) y‖ ≤ 12 * ‖x-y‖ := by
  rw [fderiv_field, fderiv_field, ← matrix_sub]
  have h (i j : Fin 3) : |(slopes c x - slopes c y) i j| ≤ 2 * ‖x-y‖ :=
    (abs_slope_sub_le (c i j) (x j) (y j)).trans
      (mul_le_mul_of_nonneg_left (abs_coord_le (x-y) j) zero_le_two)
  exact (norm_matrix_le (by positivity) h).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
