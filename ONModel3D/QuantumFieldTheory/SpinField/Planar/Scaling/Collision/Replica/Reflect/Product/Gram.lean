module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Matrix.Order

/-! The matrix of reflected inner products of a finite family is
positive semidefinite. On a product measure the entries multiply, so
the Schur product theorem gives the inequality for finite sums. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Product

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (θ π : X → X)
    (hθ : Continuous θ) (hinv : Function.Involutive θ) (hm : MeasurePreserving θ μ μ)
    (hp : ∀ f : X → ℝ, Continuous f → f ∘ π = f → 0 ≤ ∫ x, f (θ x) * f x ∂μ)
    {I : Type} [Fintype I]

private def gram (f : I → C(X,ℝ)) : Matrix I I ℝ :=
  Matrix.of fun i j => ∫ x, f i (θ x) * f j x ∂μ

include hθ hinv hm hp in
private theorem gram_pos (f : I → C(X,ℝ)) (hf : ∀ i x, f i (π x) = f i x) :
    (gram μ θ f).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun c => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply,gram,Matrix.of_apply,star_trivial]
    have he : MeasurableEmbedding θ :=
      (MeasurableEquiv.ofInvolutive θ hinv hm.measurable).measurableEmbedding
    rw [← hm.integral_comp he (fun x => f j (θ x) * f i x)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [hinv x,mul_comm]
  let H (x : X) := ∑ i, c i * f i x
  have hH : Continuous H := continuous_finsetSum _ fun i _ => continuous_const.mul (f i).continuous
  have hπ : H ∘ π = H := by funext x; simp only [Function.comp_apply,H,hf]
  have hi (i j : I) : Integrable (fun x => c i * (f i (θ x) * f j x * c j)) μ :=
    (continuous_const.mul ((((f i).continuous.comp hθ).mul (f j).continuous).mul
      continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (x) : H (θ x) * H x = ∑ i, ∑ j, c i * (f i (θ x) * f j x * c j) := by
    unfold H
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine (hp H hH hπ).trans_eq ?_
  simp only [he,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    integral_finsetSum _ (fun j _ => hi _ j),integral_const_mul,integral_mul_const,
    dotProduct,Matrix.mulVec,gram,Matrix.of_apply,star_trivial,Finset.mul_sum]

include hθ hinv hm hp in
theorem sum_nonneg [SecondCountableTopology X] (f g : I → C(X,ℝ))
    (hf : ∀ i x, f i (π x) = f i x) (hg : ∀ i x, g i (π x) = g i x) :
    0 ≤ ∫ z : X × X, (∑ i, f i (θ z.1) * g i (θ z.2)) *
      (∑ j, f j z.1 * g j z.2) ∂μ.prod μ := by
  have hA := gram_pos μ θ π hθ hinv hm hp f hf
  have hB := gram_pos μ θ π hθ hinv hm hp g hg
  have h := (hA.hadamard hB).dotProduct_mulVec_nonneg 1
  have hi (i j : I) : Integrable (fun z : X × X =>
      (f i (θ z.1) * f j z.1) * (g i (θ z.2) * g j z.2)) (μ.prod μ) :=
    (((((f i).continuous.comp hθ).mul (f j).continuous).comp continuous_fst).mul
      ((((g i).continuous.comp hθ).mul (g j).continuous).comp continuous_snd)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (z : X × X) : (∑ i, f i (θ z.1) * g i (θ z.2)) * (∑ j, f j z.1 * g j z.2) =
      ∑ i, ∑ j, (f i (θ z.1) * f j z.1) * (g i (θ z.2) * g j z.2) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  refine h.trans_eq ?_
  simp only [he,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    integral_finsetSum _ (fun j _ => hi _ j),dotProduct,Matrix.mulVec,
    Matrix.hadamard_apply,gram,Matrix.of_apply,star_trivial,Pi.one_apply,one_mul,mul_one]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (integral_prod_mul (fun x => f i (θ x) * f j x) (fun y => g i (θ y) * g j y)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Product
end
