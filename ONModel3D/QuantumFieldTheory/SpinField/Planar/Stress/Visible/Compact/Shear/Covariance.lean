module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Transport

/-!
# Geometric input for the weak stress identities

The two transformation rules involve just one stress and otherwise
magnetic labels. They are used only at injective configurations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial Stress.Geometry
open scoped Topology ContDiff RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M₁ : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2} {Δ B : ℝ}
    {n : ℕ} {x : Config 2 n} {A : Tensor}

structure Covariant (K₀ : Kernel 2) (Δ B : ℝ) : Prop where
  similar : ∀ {n : ℕ} {A : Tensor} {u : Point 2} {y : Config 2 n}, A.IsSymm →
    ∀ l : Fin n → Fin 2, Function.Injective (Fin.cons u y) →
    ∀ (Q : Tensor) (b : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      Shear.single K₀ Δ B (Q * A * Q.transpose) l
        (r • Q.mulVec u + b, fun i => r • Q.mulVec (y i) + b) =
        r ^ (-(3+(n:ℝ)*Δ)) * Shear.single K₀ Δ B A l (u,y)
  invert : ∀ {n : ℕ} {A : Tensor} {u : Point 2} {y : Config 2 n}, A.IsSymm →
    ∀ l : Fin n → Fin 2, Function.Injective (Fin.cons u y) → u ≠ 0 → (∀ i, y i ≠ 0) →
      Shear.single K₀ Δ B (Stress.reflection u * A * (Stress.reflection u).transpose) l
        (inversion u, inversion ∘ y) =
        (radius u ^ 6 * (∏ i, radius (y i)^(2*Δ))) * Shear.single K₀ Δ B A l (u,y)

theorem inverse_distinct (hx : Good x) :
    Function.Injective (Fin.cons (0 : Point 2) (inversion ∘ x)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, Insertion.Radial.inv_injective.comp hx.1⟩
  rintro ⟨i,hi⟩
  exact inv_ne (hx.2.1 i) hi

theorem polar_symmetric {Q : Tensor} (hA : A.IsSymm) :
    (Q * A * Q.transpose).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

theorem part_symmetric (a b : Fin 3) : (part a b).IsSymm := Splitting.symmetricPart_symm _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single
end
