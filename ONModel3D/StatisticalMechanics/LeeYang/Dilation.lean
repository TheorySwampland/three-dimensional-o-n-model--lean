module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Sums of squares for a positive operator and for a bounded bilinear
coupling. The two families for the coupling have the same total square
on each side, also when the operator norm equals the bound. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_squares {T : F →L[ℝ] F} (hT : T.IsPositive) :
    ∃ d : Fin (Module.finrank ℝ F) → F, ∀ y, ∑ l, ⟪d l, y⟫_ℝ^2 = ⟪y, T y⟫_ℝ := by
  have hp : (T : F →ₗ[ℝ] F).IsPositive := hT.toLinearMap
  let hs := hp.isSymmetric
  let f := hs.eigenvectorBasis rfl
  let c := hs.eigenvalues rfl
  have hc (l) : 0 ≤ c l := hp.nonneg_eigenvalues rfl l
  refine ⟨fun l => Real.sqrt (c l) • f l, fun y => ?_⟩
  have he (l) : ⟪f l, T y⟫_ℝ = c l * ⟪f l, y⟫_ℝ := by
    have h := hs.eigenvectorBasis_apply_self_apply rfl y l
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply] at h
    exact h
  rw [← f.sum_inner_mul_inner y (T y)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [he, real_inner_smul_left, mul_pow, Real.sq_sqrt (hc l), real_inner_comm y (f l)]
  ring

/-- Factor a coupling bounded by `J` through a larger space with equal weights. -/
theorem exists_dilation (L : F →L[ℝ] F) {J : ℝ} (hL : ‖L‖ ≤ J) :
    ∃ p q : Fin (Module.finrank ℝ F) ⊕ Fin (Module.finrank ℝ F) → F,
      (∀ y, ∑ l, ⟪p l, y⟫_ℝ^2 = J/2 * ‖y‖^2) ∧ (∀ y, ∑ l, ⟪q l, y⟫_ℝ^2 = J/2 * ‖y‖^2) ∧
        ∀ y z, 2 * ∑ l, ⟪p l, y⟫_ℝ * ⟪q l, z⟫_ℝ = ⟪y, L z⟫_ℝ := by
  have hJ : 0 ≤ J := (norm_nonneg L).trans hL
  rcases hJ.eq_or_lt with rfl | hJ
  · have h0 : L = 0 := norm_le_zero_iff.mp hL
    exact ⟨0, 0, by simp, by simp, by simp [h0]⟩
  let f := stdOrthonormalBasis ℝ F
  let r := Real.sqrt (J/2)
  have hr : r^2 = J/2 := Real.sq_sqrt (by positivity)
  let T : F →L[ℝ] F := (J/2) • .id ℝ F - (1/(2*J)) • (ContinuousLinearMap.adjoint L).comp L
  have hTy (y z : F) : ⟪y, T z⟫_ℝ = J/2 * ⟪y, z⟫_ℝ - 1/(2*J) * ⟪L y, L z⟫_ℝ := by
    simp [T, inner_sub_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  have hT : T.IsPositive := by
    refine (ContinuousLinearMap.isPositive_iff T).mpr ⟨fun y z => ?_, fun y => ?_⟩
    · change ⟪T y, z⟫_ℝ = ⟪y, T z⟫_ℝ
      rw [real_inner_comm, hTy, hTy, real_inner_comm y z, real_inner_comm (L y) (L z)]
    · rw [real_inner_comm, hTy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have hl : ‖L y‖^2 ≤ (J * ‖y‖)^2 := pow_le_pow_left₀ (norm_nonneg _)
        ((L.le_opNorm y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg y))) 2
      have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1/(2*J) by positivity)
      have he : 1/(2*J) * (J * ‖y‖)^2 = J/2 * ‖y‖^2 := by field_simp
      rw [he] at hm
      exact sub_nonneg.mpr hm
  obtain ⟨d, hd⟩ := exists_squares hT
  refine ⟨Sum.elim (fun l => r • f l) 0,
    Sum.elim (fun l => (r/J) • ContinuousLinearMap.adjoint L (f l)) d, fun y => ?_, fun y => ?_,
      fun y z => ?_⟩
  · have hs := f.sum_sq_inner_right y
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, inner_zero_left,
      real_inner_smul_left, mul_pow, hr, ← Finset.mul_sum, hs]
    simp
  · have hs := f.sum_sq_inner_right (L y)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, real_inner_smul_left, mul_pow,
      ContinuousLinearMap.adjoint_inner_left, ← Finset.mul_sum, hs, hd, hTy, div_pow, hr,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  · have hs := f.sum_inner_mul_inner y (L z)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, inner_zero_left,
      zero_mul, Finset.sum_const_zero, add_zero, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
    rw [← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_comm y (f l)]
    have he : 2 * (r * (r / J)) = 1 := by
      rw [← mul_div_assoc, ← sq, hr]
      field_simp
    linear_combination (⟪y, f l⟫_ℝ * ⟪f l, L z⟫_ℝ) * he

omit [FiniteDimensional ℝ F] in
/-- Dual form of the bound on a sum of squares. -/
theorem norm_combination_le {E : Type*} [Fintype E] {d : E → F} {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ y, ∑ l, ⟪d l, y⟫_ℝ^2 ≤ s^2 * ‖y‖^2) {w : E → ℝ} (hw : ∑ l, (w l)^2 ≤ 1) :
    ‖∑ l, w l • d l‖ ≤ s := by
  let y := ∑ l, w l • d l
  have he : ‖y‖^2 = ∑ l, w l * ⟪d l, y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [show y = ∑ l, w l • d l from rfl, sum_inner]
    simp only [real_inner_smul_left]
    rfl
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w fun l => ⟪d l, y⟫_ℝ
  rw [← he] at hc
  have h1 := hc.trans (mul_le_mul hw (hd y) (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one)
  change ‖y‖ ≤ s
  by_contra! hn
  have hy : 0 < ‖y‖ := hs.trans_lt hn
  have h2 : s^2 * ‖y‖^2 < (‖y‖^2)^2 := by
    rw [sq (‖y‖^2)]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hn hs two_ne_zero) (pow_pos hy 2)
  linarith only [h1, h2]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
