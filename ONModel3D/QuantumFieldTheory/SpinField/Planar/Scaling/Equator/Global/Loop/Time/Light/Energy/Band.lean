module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Diagonal
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! # Energy bands and first-order bounds for the finite flow -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy.Diagonal

open Complex Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype F] (D : Diagonal E F)

private def rotate [DecidableEq F] : Matrix F F ℂ ≃⋆ₐ[ℂ] (E →L[ℂ] E) :=
  (toEuclideanCLM (𝕜 := ℂ) (n := F)).trans D.basis.symm.conjStarAlgEquiv

private theorem rotate_coord [DecidableEq F] (w : F → ℂ) (x : E) (j : F) :
    D.basis (D.rotate (diagonal w) x) j = w j * D.basis x j := by
  change D.basis (D.basis.symm (toEuclideanCLM (𝕜 := ℂ) (n := F) (diagonal w) (D.basis x))) j = _
  rw [D.basis.apply_symm_apply, ofLp_toEuclideanCLM, mulVec_diagonal]

private theorem rotate_norm [DecidableEq F] (w : F → ℂ) : ‖D.rotate (diagonal w)‖ = ‖w‖ := by
  rw [StarAlgEquiv.norm_map, l2_opNorm_diagonal]

private theorem run_diagonal [DecidableEq F] (z : ℂ) :
    D.run z = D.rotate (diagonal fun j => exp (I * z * (D.value j : ℂ))) := by
  apply ContinuousLinearMap.ext
  intro x
  apply D.basis.injective
  ext j
  rw [D.coord, D.rotate_coord]

@[no_expose] def cut (c : ℝ) : E →L[ℂ] E := by
  classical
  exact rotate D (diagonal fun j => if D.value j ≤ c then 1 else 0)

theorem cut_coord (c : ℝ) (x : E) (j : F) :
    D.basis (D.cut c x) j = if D.value j ≤ c then D.basis x j else 0 := by
  classical
  rw [cut, D.rotate_coord]
  split_ifs <;> simp

theorem cut_star (c : ℝ) : star (D.cut c) = D.cut c := by
  classical
  rw [cut, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 2
  funext j
  by_cases hj : D.value j ≤ c <;> simp [hj]

theorem cut_norm (c : ℝ) : ‖D.cut c‖ ≤ 1 := by
  classical
  rw [cut, D.rotate_norm]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases hj : D.value j ≤ c <;> simp [hj]

theorem tail (c : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖(1 - D.cut c) * D.run ((t : ℂ) * I)‖ ≤ Real.exp (-t * c) := by
  classical
  rw [cut, D.run_diagonal, ← map_one D.rotate, ← map_sub, ← map_mul,
    ← diagonal_one, diagonal_sub, diagonal_mul_diagonal, D.rotate_norm]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun j => ?_
  by_cases hj : D.value j ≤ c
  · simpa only [ite_eq_left hj, sub_self, zero_mul, norm_zero] using (Real.exp_pos (-t * c)).le
  · rw [ite_eq_right hj, sub_zero, one_mul, Complex.norm_exp]
    have hre : (I * ((t : ℂ) * I) * (D.value j : ℂ)).re = -t * D.value j := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (le_of_lt (lt_of_not_ge hj)) (neg_nonpos.mpr ht.le)

theorem move_bound {L : ℝ} (hl : 0 ≤ L) (h : ∀ j, D.value j ≤ L) (s : ℝ) :
    ‖D.run s - 1‖ ≤ L * |s| := by
  classical
  rw [D.run_diagonal, ← map_one D.rotate, ← map_sub, ← diagonal_one, diagonal_sub, D.rotate_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hl (abs_nonneg _))).2 fun j => ?_
  change ‖exp (I * (s : ℂ) * (D.value j : ℂ)) - 1‖ ≤ L * |s|
  rw [mul_assoc, ← Complex.ofReal_mul]
  calc
    _ ≤ ‖s * D.value j‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = D.value j * |s| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.nonneg j), mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)

theorem bracket_bound {X Y : E →L[ℂ] E} (hXY : Commute X Y) {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ j, D.value j ≤ L) (s : ℝ) :
    ‖X * (D.run s * Y * D.run (-(s : ℂ))) - (D.run s * Y * D.run (-(s : ℂ))) * X‖ ≤
      (4 * ‖X‖ * ‖Y‖ * L) * |s| := by
  let P := D.run s
  let Q := D.run (-(s : ℂ))
  let B := P * Y * Q - Y
  have hQ : ‖Q‖ ≤ 1 := (Energy.flow (ι := Unit) (fun _ => D)).bound () _ (by simp)
  have hPmove : ‖P - 1‖ ≤ L * |s| := D.move_bound hl h s
  have hQmove : ‖Q - 1‖ ≤ L * |s| := by
    simpa only [Q, Complex.ofReal_neg, abs_neg] using D.move_bound hl h (-s)
  have hB : ‖B‖ ≤ 2 * ‖Y‖ * L * |s| := by
    rw [show B = (P - 1) * Y * Q + Y * (Q - 1) by dsimp only [B]; noncomm_ring]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (L * |s|) * ‖Y‖ * 1 + ‖Y‖ * (L * |s|) :=
        add_le_add (norm_mul_le_of_le (norm_mul_le_of_le hPmove le_rfl) hQ)
          (norm_mul_le_of_le le_rfl hQmove)
      _ = _ := by ring
  change ‖X * (P * Y * Q) - (P * Y * Q) * X‖ ≤ _
  rw [show X * (P * Y * Q) - (P * Y * Q) * X = X * B - B * X by
    dsimp only [B]
    rw [mul_sub, sub_mul, hXY.eq]
    abel]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ‖X‖ * (2 * ‖Y‖ * L * |s|) + (2 * ‖Y‖ * L * |s|) * ‖X‖ :=
      add_le_add (norm_mul_le_of_le le_rfl hB) (norm_mul_le_of_le hB le_rfl)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy.Diagonal
end
