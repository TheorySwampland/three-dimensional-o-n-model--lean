module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Test
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Applying the three angular tests to the two sides of the
translation Gram identity uses linearity only on smooth functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F J : Point 2 → E}

theorem test_congr (h : ∀ x : Point 2, radius x = 1 → F x = J x) (i : Fin 3) :
    test F i = test J i := by
  have he {j : Fin 3} (hj : 0 ≠ j) :
      F ∘ arc (e 0) (e j) = J ∘ arc (e 0) (e j) :=
    funext fun t => h _ ((pair_e hj).rotated t).left
  simp only [test, trace, first, second, he (by decide : (0 : Fin 3) ≠ 1),
    he (by decide : (0 : Fin 3) ≠ 2)]

theorem test_inner_left (hf : Regular F) (a : E) (i : Fin 3) :
    test (fun p => ⟪F p, a⟫) i = ⟪test F i, a⟫ := by
  have ha := pair_e (show (0 : Fin 3) ≠ 1 by decide)
  have hb := pair_e (show (0 : Fin 3) ≠ 2 by decide)
  fin_cases i
  · erw [test_zero, test_zero, real_inner_smul_left, trace, trace,
      second_inner_left hf ha, second_inner_left hf hb, inner_neg_left, inner_add_left,
      smul_eq_mul]
  · exact first_inner_left hf ha a
  · exact first_inner_left hf hb a

theorem test_inner_right (hf : Regular F) (a : E) (i : Fin 3) :
    test (fun p => ⟪a, F p⟫) i = ⟪a, test F i⟫ := by
  simpa only [real_inner_comm a] using test_inner_left hf a i

theorem Regular.inner_left (hf : Regular F) (a : E) : Regular (fun p => ⟪F p, a⟫) :=
  fun _ hx => (hf _ hx).inner ℝ contDiffAt_const

theorem Regular.inner_right (hf : Regular F) (a : E) : Regular (fun p => ⟪a, F p⟫) :=
  fun _ hx => contDiffAt_const.inner ℝ (hf _ hx)

/-- Right hand side of the translation Gram formula. -/
def rhs (i j : Fin 3) (a b c : ℝ) : ℝ :=
  a + (if i = j then 2 * b else 0) - 2 * c

private theorem deriv_rhs {a b c : ℝ → ℝ} (i j : Fin 3)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    deriv (fun t => rhs i j (a t) (b t) (c t)) =
      fun t => rhs i j (deriv a t) (deriv b t) (deriv c t) := by
  funext t
  have h₁ := (ha.differentiable (by simp) t).hasDerivAt
  have h₂ := (hb.differentiable (by simp) t).hasDerivAt
  have h₃ := (hc.differentiable (by simp) t).hasDerivAt
  by_cases hij : i = j
  · simp only [rhs, hij, ↓reduceIte]
    exact ((h₁.add (h₂.const_mul 2)).sub (h₃.const_mul 2)).deriv
  · simp only [rhs, hij, ↓reduceIte, add_zero]
    exact (h₁.sub (h₃.const_mul 2)).deriv

theorem test_rhs {a b c : Point 2 → ℝ} (i j k : Fin 3)
    (ha : Regular a) (hb : Regular b) (hc : Regular c) :
    test (fun x => rhs i j (a x) (b x) (c x)) k =
      rhs i j (test a k) (test b k) (test c k) := by
  have hf {x y : Point 2} (ho : Ortho x y) :
      first (fun v => rhs i j (a v) (b v) (c v)) x y =
      rhs i j (first a x y) (first b x y) (first c x y) :=
    congrFun (deriv_rhs i j (ha.smooth ho) (hb.smooth ho) (hc.smooth ho)) 0
  have hs {x y : Point 2} (ho : Ortho x y) :
      second (fun v => rhs i j (a v) (b v) (c v)) x y =
      rhs i j (second a x y) (second b x y) (second c x y) := by
    change deriv (deriv (fun t => rhs i j ((a ∘ arc x y) t)
      ((b ∘ arc x y) t) ((c ∘ arc x y) t))) 0 = _
    rw [deriv_rhs i j (ha.smooth ho) (hb.smooth ho) (hc.smooth ho)]
    exact congrFun (deriv_rhs i j (ha.smooth_deriv ho) (hb.smooth_deriv ho)
      (hc.smooth_deriv ho)) 0
  fin_cases k
  · change test _ 0 = rhs i j (test a 0) (test b 0) (test c 0)
    simp only [test_zero, trace, hs (pair_e (by decide : (0 : Fin 3) ≠ 1)),
      hs (pair_e (by decide : (0 : Fin 3) ≠ 2)), smul_eq_mul]
    unfold rhs
    split <;> ring
  · exact hf (pair_e (by decide : (0 : Fin 3) ≠ 1))
  · exact hf (pair_e (by decide : (0 : Fin 3) ≠ 2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
