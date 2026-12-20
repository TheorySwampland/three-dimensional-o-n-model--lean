module

public import ONModel3D.StatisticalMechanics.Prism.Edge
import Mathlib.LinearAlgebra.BilinearMap

/-! The bilinear form for a real insertion at one transfer step,
ising-ii/prism/layer.md, lines 31–47, and sampling.md, lines 18–30. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer

open MeasureTheory

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
    (A : Transfer X)

omit [T2Space X] in
private theorem observable_integrable (D : C(X × X, ℝ)) (f g : C(X, ℝ)) :
    Integrable (fun z => D z * (f z.1 * (A.T z.1 z.2 * g z.2))) (A.ρ.prod A.ρ) :=
  (D.continuous.mul ((f.continuous.comp continuous_fst).mul
    (A.continuous_link.mul (g.continuous.comp continuous_snd)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

def observable (D : C(X × X, ℝ)) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun f g => ∫ z, D z * (f z.1 * (A.T z.1 z.2 * g z.2)) ∂A.ρ.prod A.ρ)
    (fun f f' g => by
      simp only [ContinuousMap.add_apply, add_mul, mul_add]
      exact integral_add (A.observable_integrable D f g) (A.observable_integrable D f' g))
    (fun c f g => by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ c,
        integral_const_mul])
    (fun f g g' => by
      simp only [ContinuousMap.add_apply, mul_add]
      exact integral_add (A.observable_integrable D f g) (A.observable_integrable D f g'))
    (fun c f g => by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul])

omit [T2Space X] in
theorem observable_apply (D : C(X × X, ℝ)) (f g : C(X, ℝ)) :
    A.observable D f g =
      ∫ x, ∫ y, D (x,y) * (f x * (A.T x y * g y)) ∂A.ρ ∂A.ρ :=
  integral_prod _ (A.observable_integrable D f g)

theorem observable_edge (D : C(X × X, ℝ)) (i j : ℕ) :
    A.observable D (A.state i) (A.state j) / A.partition (i + 1 + j) =
      ∫ z, D z ∂(A.edge i j).toMeasure := by
  rw [integral_edge]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer
end
end
