module

public import Mathlib.Analysis.Matrix.Order

/-! # Gram padding from the spectral sign of a Hermitian difference -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The square roots of the two spectral parts equalize the padded Gram matrices.
The spectral sign attains the resulting total trace. -/
theorem padding {F : Type*} [Fintype F] [DecidableEq F]
    (P Q : Matrix F F ℂ) (hp : P.IsHermitian) (hq : Q.IsHermitian) :
    ∃ S T Z : Matrix F F ℂ, P + Sᴴ*S = Q + Tᴴ*T ∧ ‖Z‖ ≤ 1 ∧
      ((Sᴴ*S).trace + (Tᴴ*T).trace).re ≤ (Matrix.trace ((P-Q)*Z)).re := by
  have hd := hp.sub hq
  let eigen := hd.eigenvalues
  let rotate := Unitary.conjStarAlgAut ℂ _ hd.eigenvectorUnitary
  let lift (a : F → ℝ) := rotate (diagonal fun i => (a i : ℂ))
  let s (i : F) := Real.sqrt (max (-eigen i) 0)
  let t (i : F) := Real.sqrt (max (eigen i) 0)
  let sign (i : F) : ℝ := if 0 ≤ eigen i then 1 else -1
  have hdiff : P-Q = lift eigen := hd.spectral_theorem
  have hadd (a b : F → ℝ) : lift (a+b) = lift a + lift b := by
    simp only [lift,← map_add,diagonal_add]
    congr 2
    funext i
    exact Complex.ofReal_add _ _
  have hmul (a b : F → ℝ) : lift (a*b) = lift a * lift b := by
    simp only [lift,← map_mul,diagonal_mul_diagonal]
    congr 2
    funext i
    exact Complex.ofReal_mul _ _
  have hstar (a : F → ℝ) : (lift a)ᴴ = lift a := by
    rw [← star_eq_conjTranspose]
    simp only [lift,← map_star,star_eq_conjTranspose,diagonal_conjTranspose]
    congr 2
    funext i
    simp
  have hsqrt (r : ℝ) : Real.sqrt (max r 0) * Real.sqrt (max r 0) = max r 0 :=
    Real.mul_self_sqrt (le_max_right r 0)
  have hpoint (i : F) : eigen i + s i * s i = t i * t i ∧
      s i * s i + t i * t i = eigen i * sign i := by
    dsimp only [s,t,sign]
    rw [hsqrt,hsqrt]
    by_cases hi : 0 ≤ eigen i
    · simp [hi]
    · have hle : eigen i ≤ 0 := le_of_not_ge hi
      simp [hi,max_eq_left (neg_nonneg.mpr hle),max_eq_right hle]
  refine ⟨lift s,lift t,lift sign,?_,?_,?_⟩
  · rw [hstar,hstar,← hmul,← hmul]
    have hsum : lift eigen + lift (s*s) = lift (t*t) := by
      rw [← hadd]
      exact congrArg lift (funext fun i => (hpoint i).1)
    calc
      P + lift (s*s) = Q + (lift eigen + lift (s*s)) := by
        rw [← hdiff,← add_assoc,add_comm Q (P-Q),sub_add_cancel]
      _ = Q + lift (t*t) := by rw [hsum]
  · change ‖Unitary.conjStarAlgAut ℂ _ hd.eigenvectorUnitary
      (diagonal fun i => (sign i : ℂ))‖ ≤ 1
    rw [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    simp only [Complex.norm_real,Real.norm_eq_abs,sign]
    split <;> simp
  · have hsum : lift (s*s) + lift (t*t) = lift eigen * lift sign := by
      rw [← hadd,← hmul]
      exact congrArg lift (funext fun i => (hpoint i).2)
    rw [hstar,hstar,← hmul,← hmul,← trace_add,hsum,← hdiff]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
