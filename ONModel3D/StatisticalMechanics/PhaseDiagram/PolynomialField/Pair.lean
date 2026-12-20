module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Twist
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators

/-! The two coordinate blocks of the vector in embedding/polynomial.md,
lines 53–61. Their Gram expansion supplies the crossing-bond factors in
the reflection argument of line 81. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Generator

open scoped InnerProductSpace

variable {I X : Type*} [Fintype I] [TopologicalSpace X] (B : Generator (EuclideanSpace ℝ I))

def pair (δ : ℝ) (v : X → EuclideanSpace ℝ I) (hv : Continuous v) : I ⊕ I → C(ℝ × X, ℝ)
  | .inl i => ⟨fun p => Real.sqrt (1 - δ) * v p.2 i,
      ((EuclideanSpace.proj i).continuous.comp (hv.comp continuous_snd)).const_mul _⟩
  | .inr i => ⟨fun p => Real.sqrt δ * B.rotation (p.1 / δ) (v p.2) i,
      ((EuclideanSpace.proj i).continuous.comp (B.continuous_rotation.comp
        ((continuous_fst.div_const δ).prodMk (hv.comp continuous_snd)))).const_mul _⟩

private theorem sum_scaled_pair {t : ℝ} (ht : 0 ≤ t) (x y : EuclideanSpace ℝ I) :
    (∑ i, Real.sqrt t * x i * (Real.sqrt t * y i)) = t * ⟪x, y⟫_ℝ := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt ht]

theorem pair_sum {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    (v : X → EuclideanSpace ℝ I) (hv : Continuous v) (p q : ℝ × X) :
    (∑ i, B.pair δ v hv i p * B.pair δ v hv i q) =
      B.twist δ (p.1 - q.1) (v p.2) (v q.2) := by
  rw [Fintype.sum_sum_type, B.twist_sub]
  exact congrArg₂ (· + ·) (sum_scaled_pair (sub_nonneg.mpr hδ.2) (v p.2) (v q.2))
    (sum_scaled_pair hδ.1 (B.rotation (p.1 / δ) (v p.2)) (B.rotation (q.1 / δ) (v q.2)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Generator
