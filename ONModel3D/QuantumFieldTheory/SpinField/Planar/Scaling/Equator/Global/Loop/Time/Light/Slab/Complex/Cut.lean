module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Complex powers for the empty part of a slab -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Matrix
open scoped Matrix.Norms.L2Operator

/-- On the kernel the empty interval is zero. Each nonzero eigenvalue uses the
usual complex power with the real logarithm. -/
def cutPower (a : ℝ) (z : ℂ) : ℂ :=
  if a = 0 then 0 else (a : ℂ)^z

private theorem cutPower_entire (a : ℝ) : Differentiable ℂ (cutPower a) := by
  by_cases ha : a = 0
  · change Differentiable ℂ (fun z : ℂ => if a = 0 then 0 else (a : ℂ)^z)
    simp only [ite_eq_left ha]
    exact differentiable_const _
  · change Differentiable ℂ (fun z : ℂ => if a = 0 then 0 else (a : ℂ)^z)
    simp only [ite_eq_right ha]
    exact differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ha))

private theorem cutPower_nat (a : ℝ) {n : ℕ} (hn : 0 < n) :
    cutPower a (n : ℂ) = (a : ℂ)^n := by
  by_cases ha : a = 0
  · simp only [ha, cutPower, ite_true, Complex.ofReal_zero, zero_pow hn.ne']
  · rw [cutPower, ite_eq_right ha, Complex.cpow_natCast]

private theorem cutPower_split (a : ℝ) (n : ℕ) (z : ℂ) :
    cutPower a z = (a : ℂ)^n * cutPower a (z-(n : ℂ)) := by
  by_cases ha : a = 0
  · simp only [cutPower, ite_eq_left ha, mul_zero]
  · simp only [cutPower, ite_eq_right ha]
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha),
      add_comm (n : ℂ), sub_add_cancel]

theorem cutPower_norm_le {a : ℝ} (ha : a ∈ Set.Icc 0 1)
    {z : ℂ} {n : ℕ} (hz : (n : ℝ) ≤ z.re) : ‖cutPower a z‖ ≤ a^n := by
  by_cases h : a = 0
  · rw [cutPower, ite_eq_left h, norm_zero]
    exact pow_nonneg ha.1 _
  · have hpos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm h)
    rw [cutPower, ite_eq_right h, Complex.norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hpos ha.2 hz

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] (A : E →L[ℂ] E) (hp : A.IsPositive)

private abbrev basis := hp.toLinearMap.isSymmetric.eigenvectorBasis rfl
private abbrev value := hp.toLinearMap.isSymmetric.eigenvalues rfl

private def rotate : Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ
    ≃⋆ₐ[ℂ] (E →L[ℂ] E) :=
  (toEuclideanCLM (𝕜 := ℂ) (n := Fin (Module.finrank ℂ E))).trans
    (basis A hp).repr.symm.conjStarAlgEquiv

/-- The complex power of a positive operator, with all kernel vectors set to zero. -/
@[no_expose] def cut (z : ℂ) : E →L[ℂ] E :=
  rotate A hp (diagonal fun j => cutPower (value A hp j) z)

theorem cut_coord (z : ℂ) (x : E) (j : Fin (Module.finrank ℂ E)) :
    (hp.toLinearMap.isSymmetric.eigenvectorBasis rfl).repr (cut A hp z x) j =
      cutPower (hp.toLinearMap.isSymmetric.eigenvalues rfl j) z *
        (hp.toLinearMap.isSymmetric.eigenvectorBasis rfl).repr x j := by
  let b := basis A hp
  let d := diagonal fun j => cutPower (value A hp j) z
  change b.repr (b.repr.symm (toEuclideanCLM (𝕜 := ℂ) d (b.repr x))) j =
    cutPower (value A hp j) z * b.repr x j
  rw [b.repr.apply_symm_apply, ofLp_toEuclideanCLM]
  exact mulVec_diagonal _ _ j

omit [CompleteSpace E] in
theorem pow_coord (n : ℕ) (x : E) (j : Fin (Module.finrank ℂ E)) :
    (hp.toLinearMap.isSymmetric.eigenvectorBasis rfl).repr ((A^n) x) j =
      (hp.toLinearMap.isSymmetric.eigenvalues rfl j : ℂ)^n *
        (hp.toLinearMap.isSymmetric.eigenvectorBasis rfl).repr x j := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self, one_mul]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hcoord : (basis A hp).repr (A ((A^n) x)) j =
        (value A hp j : ℂ) * (basis A hp).repr ((A^n) x) j :=
      hp.toLinearMap.isSymmetric.eigenvectorBasis_apply_self_apply rfl ((A^n) x) j
    refine hcoord.trans ?_
    rw [ih, pow_succ', mul_assoc]

omit [CompleteSpace E] in
theorem eigenvalue_mem (hA : ‖A‖ ≤ 1) (j : Fin (Module.finrank ℂ E)) :
    hp.toLinearMap.isSymmetric.eigenvalues rfl j ∈ Set.Icc 0 1 := by
  have hpos : 0 ≤ value A hp j := hp.toLinearMap.nonneg_eigenvalues rfl j
  have hev : A (basis A hp j) = (value A hp j : ℂ) • basis A hp j :=
    hp.toLinearMap.isSymmetric.apply_eigenvectorBasis rfl j
  refine ⟨hpos, ?_⟩
  calc
    value A hp j = ‖A (basis A hp j)‖ := by
      rw [hev, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos, (basis A hp).norm_eq_one, mul_one]
    _ ≤ ‖A‖ * ‖basis A hp j‖ := A.le_opNorm _
    _ = ‖A‖ := by rw [(basis A hp).norm_eq_one, mul_one]
    _ ≤ 1 := hA

theorem cut_entire : Differentiable ℂ (cut A hp) := by
  let M := ((rotate A hp).toAlgEquiv.toLinearMap.comp
    (diagonalLinearMap (Fin (Module.finrank ℂ E)) ℂ ℂ)).toContinuousLinearMap
  exact M.differentiable.comp (differentiable_pi.mpr fun j => cutPower_entire _)

theorem cut_differentiableOn : DifferentiableOn ℂ (cut A hp) {z : ℂ | 0 < z.re} :=
  (cut_entire A hp).differentiableOn

theorem cut_nat {n : ℕ} (hn : 0 < n) : cut A hp (n : ℂ) = A^n := by
  apply ContinuousLinearMap.ext
  intro x
  apply (basis A hp).repr.injective
  ext j
  exact (cut_coord A hp _ x j).trans ((congrArg (· * _) (cutPower_nat _ hn)).trans
    (pow_coord A hp n x j).symm)

theorem cut_split (n : ℕ) (z : ℂ) : cut A hp z = A^n * cut A hp (z-(n : ℂ)) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (basis A hp).repr.injective
  ext j
  change (basis A hp).repr (cut A hp z x) j =
    (basis A hp).repr ((A^n * cut A hp (z-(n : ℂ))) x) j
  have hpow := pow_coord A hp n (cut A hp (z-(n : ℂ)) x) j
  rw [cut_coord A hp z x j, mul_apply_eq_comp]
  refine Eq.trans ?_ hpow.symm
  rw [cut_coord A hp (z-(n : ℂ)) x j, cutPower_split _ n z, mul_assoc]

theorem cut_bound (hA : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) : ‖cut A hp z‖ ≤ 1 := by
  rw [cut, StarAlgEquiv.norm_map (rotate A hp), l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  simpa only [pow_zero] using
    cutPower_norm_le (eigenvalue_mem A hp hA j) (n := 0) (by simpa only [Nat.cast_zero] using hz)

end Operator

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
