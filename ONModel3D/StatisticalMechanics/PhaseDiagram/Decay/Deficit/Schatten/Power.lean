module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Factor
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! Powers of a positive matrix and their monotonicity for the exponents in the unit
interval, used in positive/dominance.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {p q θ : ℝ} {A B : Matrix n n ℝ}

/-- The power of a positive matrix. -/
def power (hA : A.PosSemidef) (θ : ℝ) : Matrix n n ℝ := func hA.isHermitian fun x => x ^ θ

theorem power_posSemidef (hA : A.PosSemidef) (θ : ℝ) : (power hA θ).PosSemidef :=
  func_posSemidef _ fun i => Real.rpow_nonneg (hA.eigenvalues_nonneg i) θ

theorem func_eq_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) : func hA f = cfc f A := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  refine Matrix.ext fun a b => ?_
  rw [func, Matrix.sum_apply, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.smul_apply, vecMulVec_apply]
  simp only [eigenvector, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]
  rw [star_eq_conjTranspose, conjTranspose_apply, star_trivial]
  simp only [IsHermitian.eigenvectorUnitary_apply]
  ring

open scoped Matrix.Norms.L2Operator in
/-- The Löwner–Heinz inequality. -/
theorem power_mono (hA : A.PosSemidef) (hB : B.PosSemidef) (h : Below A B) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : Below (power hA θ) (power hB θ) := by
  let φ : Matrix n n ℝ →⋆ₐ[ℝ] Matrix n n ℂ :=
    { (Complex.ofRealAm : ℝ →ₐ[ℝ] ℂ).mapMatrix with
      map_star' := fun M => Matrix.ext fun i j => by
        simp [star_eq_conjTranspose] }
  have hφ (M : Matrix n n ℝ) (i j : n) : φ M i j = (M i j : ℂ) := rfl
  have hc : Continuous φ := continuous_matrix fun i j =>
    Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)
  have hs {M : Matrix n n ℝ} (hM : M.PosSemidef) : (φ M).PosSemidef := by
    obtain ⟨W,hW,rfl⟩ := exists_root hM
    have h2 : φ (W * W) = (φ W)ᴴ * φ W := by
      rw [map_mul, ← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, posSemidef_transpose hW]
    rw [h2]
    exact posSemidef_conjTranspose_mul_self _
  have hp {M : Matrix n n ℝ} (hM : M.PosSemidef) : φ (power hM θ) = φ M ^ θ := by
    rw [power, func_eq_cfc, CFC.rpow_eq_cfc_real (nonneg_iff_posSemidef.mpr (hs hM))]
    exact φ.map_cfc _ M ((Matrix.finite_real_spectrum).continuousOn _) hc hM.isHermitian
      (hs hM).isHermitian
  have h2 : φ A ≤ φ B := by
    rw [Matrix.le_iff, ← map_sub]
    exact hs h
  have h3 := CFC.rpow_le_rpow (p := θ) ⟨h0,h1⟩ h2
  rw [← hp hA, ← hp hB, Matrix.le_iff, ← map_sub] at h3
  refine posSemidef_iff.mpr ⟨(func_isHermitian _).sub (func_isHermitian _), fun x => ?_⟩
  have h4 := h3.dotProduct_mulVec_nonneg fun i => (x i : ℂ)
  have h5 : star (fun i => (x i : ℂ)) ⬝ᵥ φ (power hB θ - power hA θ) *ᵥ (fun i => (x i : ℂ)) =
      ((x ⬝ᵥ (power hB θ - power hA θ) *ᵥ x : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, hφ, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    push_cast
    rfl
  rw [h5] at h4
  exact_mod_cast h4

theorem norm_power (hA : A.PosSemidef) (hp : 1 ≤ p) (hq : 1 ≤ q) (h : θ * q = p) :
    norm q (power hA θ) = norm p A ^ θ := by
  have hq0 : 0 < q := by linarith
  refine (Real.rpow_left_inj (norm_nonneg q _) (Real.rpow_nonneg (norm_nonneg p A) θ)
    hq0.ne').mp ?_
  rw [← Real.rpow_mul (norm_nonneg p A), h, norm_rpow_posSemidef hp hA, power,
    norm_func_rpow _ hq fun i => Real.rpow_nonneg (hA.eigenvalues_nonneg i) θ]
  exact sum_congr rfl fun i _ => by rw [← Real.rpow_mul (hA.eigenvalues_nonneg i), h]

theorem trace_power_mul (hA : A.PosSemidef) (hp : 1 ≤ p) :
    trace (power hA (p-1) * A) = norm p A ^ p := by
  have h1 : power hA (p-1) * A = func hA.isHermitian fun x => x ^ p := by
    refine (congrArg (power hA (p-1) * ·) (func_id hA.isHermitian)).symm.trans ?_
    simp only [power, func_mul]
    refine func_congr _ fun i => ?_
    rw [← Real.rpow_add_one' (hA.eigenvalues_nonneg i) (by linarith), sub_add_cancel]
  rw [h1, norm_rpow_posSemidef hp hA, func, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [trace_smul, trace_vecMulVec, eigenvector_dot, ite_eq_left rfl, smul_eq_mul, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
