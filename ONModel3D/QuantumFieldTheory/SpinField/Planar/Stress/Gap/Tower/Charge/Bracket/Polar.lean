module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh transpose_integrable)
open WardFlux (jac)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

/-! The infinitesimal tensor rotation commutes with symmetrization.
After contracting the two basis indices, the same rotation acts on
the full matrix weight. -/

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι : Type} {Y : ι → PointSource n}
    {τ : Fin 3 × Fin 3 → ι} {H : PointSource.Collection ι}
    {m : ℕ} {l : Fin m → ι} {y : Config 2 m} {x : Point 2}
    {V W : Point 2 → Point 2} {f g : Point 2 → ℝ}

open Shell.Visitor (Schedule)
open Splitting (symmetricPart)

variable {R : ℕ → ℕ+} {Δ B C : ℝ}

def matrixRead (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (x : Point 2) : Tensor →ₗ[ℝ] ℝ where
  toFun A := T H τ l y A x
  map_add' A B := by
    simp only [T,Matrix.add_apply,add_div,add_mul,Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [T,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum,mul_div_assoc,mul_assoc]

def matrixRotation (V : Point 2 → Point 2) (x : Point 2) : Tensor →ₗ[ℝ] Tensor :=
  LinearMap.mulLeft ℝ (skew V x) - LinearMap.mulRight ℝ (skew V x)

theorem matrixRotation_apply (V : Point 2 → Point 2) (x : Point 2) (A : Tensor) :
    matrixRotation V x A = variation V x A := rfl

theorem skew_transpose (V : Point 2 → Point 2) (x : Point 2) :
    (skew V x).transpose = -skew V x := by
  ext a b
  simp only [Matrix.transpose_apply,Matrix.neg_apply,skew]
  ring

theorem variation_transpose (V : Point 2 → Point 2) (x : Point 2) (A : Tensor) :
    variation V x A.transpose = (variation V x A).transpose := by
  simp only [variation, Matrix.transpose_sub, Matrix.transpose_mul, skew_transpose,
    mul_neg,neg_mul,neg_sub_neg]

theorem variation_symm (V : Point 2 → Point 2) (x : Point 2) (A : Tensor) :
    variation V x (symmetricPart A) = symmetricPart (variation V x A) := by
  rw [symmetricPart,symmetricPart,← matrixRotation_apply,map_smul,map_add,
    matrixRotation_apply,matrixRotation_apply,variation_transpose]

theorem weighted_variation (hn : Tendsto n atTop atTop)
    (hs : Schedule Δ B z (mesh ∘ n) R C) (hH : PointSource.Joint ν Y H)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress hn hs (Insertion.pair t)).X)
    (l : Fin m → ι) (hi : Function.Injective (Fin.cons x y))
    (V : Point 2 → Point 2) (A : Tensor) :
    (∑ a, ∑ b, A a b / 2 * T H τ l y (variation V x (Insertion.pair (a,b))) x) =
      T H τ l y (variation V x A) x := by
  let L := (matrixRead H τ l y x).comp (matrixRotation V x)
  have he : (∑ a, ∑ b, A a b / 2 * T H τ l y (variation V x (Insertion.pair (a,b))) x) =
      L (symmetricPart A) := by
    rw [← Magnetic.pair_sum,map_sum,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul,smul_eq_mul]
    rfl
  rw [he]
  change T H τ l y (variation V x (symmetricPart A)) x = _
  rw [variation_symm,T_symmetric hn hs hH hτ l hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
