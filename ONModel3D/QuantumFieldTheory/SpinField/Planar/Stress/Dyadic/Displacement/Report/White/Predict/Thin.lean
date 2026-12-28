module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Trim

/-!
# Coordinate thinning of an independent Gaussian report
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict


open Matrix

variable {I J : Type} [Fintype I] [Fintype J]

def select [DecidableEq J] (e : I ↪ J) (a : I → ℝ) : Matrix I J ℝ :=
  fun i j => if j = e i then a i else 0

omit [Fintype I] in
theorem select_mulVec [DecidableEq J] (e : I ↪ J) (a : I → ℝ)
    (v : Gaussian.Table J) (i : I) :
    (select e a *ᵥ v) i = a i * v (e i) := by
  simp [mulVec, dotProduct, select, ite_mul]

omit [Fintype I] in
theorem select_covariance [DecidableEq I] [DecidableEq J] (e : I ↪ J) (a : I → ℝ)
    (i j : I) :
    (select e a * (select e a)ᵀ) i j = if i = j then a i ^ 2 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · by_cases h : i = j
    · subst j
      simp [select, sq]
    · simp [select, h, e.injective.ne h]
  · intro k _ hk
    simp [select, hk]
  · simp

theorem complement [DecidableEq I] [DecidableEq J] (e : I ↪ J) {a : I → ℝ}
    (ha : ∀ i, a i ^ 2 ≤ 1) :
    let A := select e a
    let B := select (Function.Embedding.refl I) (fun i => Real.sqrt (1 - a i ^ 2))
    A * Aᵀ + B * Bᵀ = 1 := by
  ext i j
  rw [Matrix.add_apply, select_covariance, select_covariance, Matrix.one_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, Real.sq_sqrt (sub_nonneg.mpr (ha i))]
    ring
  · simp only [ite_eq_right h, add_zero]

/-- A test of any thinned signal may be simulated as a bounded
measurable test of the stronger full observation. -/
theorem thin (e : I ↪ J) {a : I → ℝ} (ha : ∀ i, a i ^ 2 ≤ 1)
    {q : Gaussian.Table I → ℝ} (hq : Gap.Report.Test q 1) :
    ∃ q' : Gaussian.Table J → ℝ, Gap.Report.Test q' 1 ∧
      ∀ v : Gaussian.Table J, Gaussian.smooth q' v =
        Gaussian.smooth q (fun i => a i * v (e i)) := by
  classical
  refine ⟨_, Gaussian.trim_test (select e a)
    (select (Function.Embedding.refl I) (fun i => Real.sqrt (1 - a i ^ 2))) hq, fun v => ?_⟩
  rw [Gaussian.smooth_trim (complement e ha) hq]
  exact congrArg (Gaussian.smooth q) (funext (select_mulVec e a v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict
end
