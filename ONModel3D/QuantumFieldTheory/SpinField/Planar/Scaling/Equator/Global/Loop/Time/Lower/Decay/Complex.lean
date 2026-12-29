module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Covariance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Covariance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Complex

/-! A bound for two real contractions yields a dimension-independent
bound for two complex contractions in the same real density matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Decay

open Filter Matrix UniqueCFT.Entropy
open Light.Lift (expect real_trace)
open scoped Matrix.Norms.L2Operator Kronecker

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
private theorem vector_norm (v : EuclideanSpace ℝ I) :
    ‖(WithLp.toLp 2 (fun i => (v i:ℂ)) : EuclideanSpace ℂ I)‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Complex.norm_real]

theorem norm_real_part (X : Matrix I I ℂ) : ‖X.map Complex.re‖ ≤ ‖X‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let u : EuclideanSpace ℂ I := WithLp.toLp 2 fun i => (v i:ℂ)
  have h := ((toEuclideanCLM (𝕜 := ℂ) (n := I) X).le_opNorm u)
  rw [Matrix.l2_opNorm_toEuclideanCLM,show ‖u‖ = ‖v‖ from vector_norm v] at h
  refine le_trans ?_ h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : (toEuclideanCLM (𝕜 := ℝ) (n := I) (X.map Complex.re) v) i =
      ((toEuclideanCLM (𝕜 := ℂ) (n := I) X u) i).re := by
    simp only [ofLp_toEuclideanCLM,u,Matrix.mulVec,dotProduct,
      Matrix.map_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
  rw [he,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

theorem norm_imaginary_part (X : Matrix I I ℂ) : ‖X.map Complex.im‖ ≤ ‖X‖ := by
  have h : X.map Complex.im = ((-Complex.I) • X).map Complex.re := by
    ext i j
    simp [Complex.mul_re]
  rw [h]
  exact (norm_real_part _).trans_eq (by rw [norm_smul,norm_neg,Complex.norm_I,one_mul])

omit [DecidableEq I] in
private theorem imaginary_trace (ρ : Matrix I I ℝ) (X : Matrix I I ℂ) :
    (expect ρ X).im = (ρ * X.map Complex.im).trace := by
  simp only [expect,Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.map_apply,
    Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

def realCovariance (ρ : Matrix (I × J) (I × J) ℝ) (X : Matrix I I ℝ) (Y : Matrix J J ℝ) : ℝ :=
  (ρ * (X ⊗ₖ Y)).trace - (Mutual.product ρ * (X ⊗ₖ Y)).trace

theorem complex_bound (ρ : Matrix (I × J) (I × J) ℝ) {ε : ℝ}
    (h : ∀ (X : Matrix I I ℝ) (Y : Matrix J J ℝ), ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      |realCovariance ρ X Y| ≤ ε)
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖expect ρ (X ⊗ₖ Y) - expect (Mutual.product ρ) (X ⊗ₖ Y)‖ ≤ 4*ε := by
  have hr (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
      (A ⊗ₖ B).map Complex.re =
        A.map Complex.re ⊗ₖ B.map Complex.re - A.map Complex.im ⊗ₖ B.map Complex.im := by
    ext i j
    simp only [Matrix.map_apply,kroneckerMap_apply,Matrix.sub_apply,Complex.mul_re]
  have hi (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
      (A ⊗ₖ B).map Complex.im =
        A.map Complex.re ⊗ₖ B.map Complex.im + A.map Complex.im ⊗ₖ B.map Complex.re := by
    ext i j
    simp only [Matrix.map_apply,kroneckerMap_apply,Matrix.add_apply,Complex.mul_im]
  have hXR := (norm_real_part X).trans hX
  have hYR := (norm_real_part Y).trans hY
  have hXI := (norm_imaginary_part X).trans hX
  have hYI := (norm_imaginary_part Y).trans hY
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hR : |(expect ρ (X ⊗ₖ Y) - expect (Mutual.product ρ) (X ⊗ₖ Y)).re| ≤ ε+ε := by
    rw [Complex.sub_re,real_trace,real_trace,hr,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub]
    rw [show
      ((ρ * (X.map Complex.re ⊗ₖ Y.map Complex.re)).trace -
        (ρ * (X.map Complex.im ⊗ₖ Y.map Complex.im)).trace) -
      ((Mutual.product ρ * (X.map Complex.re ⊗ₖ Y.map Complex.re)).trace -
        (Mutual.product ρ * (X.map Complex.im ⊗ₖ Y.map Complex.im)).trace) =
      realCovariance ρ (X.map Complex.re) (Y.map Complex.re) -
        realCovariance ρ (X.map Complex.im) (Y.map Complex.im) by simp only [realCovariance]; ring]
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (h _ _ hXR hYR) (h _ _ hXI hYI))
  have hI : |(expect ρ (X ⊗ₖ Y) - expect (Mutual.product ρ) (X ⊗ₖ Y)).im| ≤ ε+ε := by
    rw [Complex.sub_im,imaginary_trace,imaginary_trace,hi,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add]
    rw [show
      ((ρ * (X.map Complex.re ⊗ₖ Y.map Complex.im)).trace +
        (ρ * (X.map Complex.im ⊗ₖ Y.map Complex.re)).trace) -
      ((Mutual.product ρ * (X.map Complex.re ⊗ₖ Y.map Complex.im)).trace +
        (Mutual.product ρ * (X.map Complex.im ⊗ₖ Y.map Complex.re)).trace) =
      realCovariance ρ (X.map Complex.re) (Y.map Complex.im) +
        realCovariance ρ (X.map Complex.im) (Y.map Complex.re) by simp only [realCovariance]; ring]
    exact (abs_add_le _ _).trans (add_le_add (h _ _ hXR hYI) (h _ _ hXI hYR))
  linarith only [hR,hI]

theorem covBound_of_real {l : Filter Light.Index} {P Q : Light.Patch} {ε : ℝ}
    (h : ∀ᶠ i in l, ∀ (X : Matrix (P.space i) (P.space i) ℝ)
      (Y : Matrix ((P.remove Q).space i) ((P.remove Q).space i) ℝ), ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      |realCovariance (P.joint Q i) X Y| ≤ ε) :
    Splitting.CovBound l P Q (4*ε) := by
  unfold Splitting.CovBound
  exact h.mono fun _ hi X Y hX hY => complex_bound _ hi X Y hX hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Decay
end
