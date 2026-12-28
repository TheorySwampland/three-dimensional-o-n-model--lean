module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump

/-!
# Separation of joint moments away from collisions

Ordered compact product sources span a dense subspace of the tests flat
on the coincidence locus. Splitting each factor into real and imaginary
parts preserves the disjointness of its support from the other factors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate

open Critical OSReconstruction QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open Critical.Rotation (productTest productTest_apply moment_product)

variable {μ η : FieldLaw 2} {M N : MomentFamily 2}

private theorem ordered (hm : RepresentsMoments μ M) (hn : RepresentsMoments η N)
    (he : ∀ i, read i μ = read i η) {n : ℕ} (l : Fin n → Fin 2)
    (P : OSIIOrderedCompactProductSource 2 n) :
    M n l (SchwartzMap.productTensor P.factors) =
      N n l (SchwartzMap.productTensor P.factors) := by
  let r : Fin 2 → ℂ →L[ℝ] ℝ := ![Complex.reCLM, Complex.imCLM]
  let c : Fin 2 → ℂ := ![1, Complex.I]
  let u := fun (b : Fin n → Fin 2) (i : Fin n) =>
    SchwartzMap.postcompCLM (r (b i)) (P.factors i)
  have split (z : ℂ) : z = ∑ j, c j * (r j z : ℂ) := by
    simp only [Fin.sum_univ_two, c, r, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.reCLM_apply, Complex.imCLM_apply, one_mul]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have ht : SchwartzMap.productTensor P.factors =
      ∑ b : Fin n → Fin 2, (∏ i, c (b i)) • productTest (u b) := by
    apply SchwartzMap.ext
    intro x
    rw [SchwartzMap.productTensor_apply, Finset.prod_congr rfl
      (fun i _ => split (P.factors i (x i))), Fintype.prod_sum]
    simp only [sum_apply, smul_apply, smul_eq_mul, productTest_apply, u,
      SchwartzMap.postcompCLM_apply, Complex.ofReal_prod, Finset.prod_mul_distrib]
  rw [ht, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc (i : Fin n) : HasCompactSupport ⇑(u b i) :=
    (P.factor_compact i).comp_left (g := r (b i)) (map_zero _)
  have hs (i : Fin n) : tsupport ⇑(u b i) ⊆ tsupport ⇑(P.factors i) :=
    tsupport_comp_subset (g := r (b i)) (map_zero _) _
  have hd : FirstZero.Ball.Separate (u b) := fun i j hij =>
    (P.pairwise_disjoint_tsupport i j hij).mono (hs i) (hs j)
  rw [map_smul, map_smul]
  refine congrArg ((∏ i, c (b i)) • ·) ((moment_product hm l (u b)).trans ?_)
  exact (congrArg Complex.ofReal (he ⟨n, l, u b, hc, hd⟩)).trans
    (moment_product hn l (u b)).symm

/-- The separated real words determine the joint distribution on the full
Schwartz subspace flat on every coincidence diagonal. -/
theorem off_flat (hm : RepresentsMoments μ M) (hn : RepresentsMoments η N)
    (he : ∀ i, read i μ = read i η) (n : ℕ) (l : Fin n → Fin 2)
    (f : QFTInfra.Foundation.Test 2 n) (hf : VanishesOnDiagonal f) :
    M n l f = N n l f := by
  let A : ZeroDiagonalSchwartz 2 n →L[ℂ] ℂ :=
    (M n l).comp (_root_.zeroDiagonalSubmodule 2 n).subtypeL
  let B : ZeroDiagonalSchwartz 2 n →L[ℂ] ℂ :=
    (N n l).comp (_root_.zeroDiagonalSubmodule 2 n).subtypeL
  have h : A = B := by
    apply ContinuousLinearMap.ext_on (s := orderedCompactProductTensorSet (d := 2) n)
      (orderedCompactProductTensorSubmodule_dense_zeroDiagonal n)
    rintro _ ⟨P, rfl⟩
    exact ordered hm hn he l P
  exact DFunLike.congr_fun h (⟨f, hf⟩ : ZeroDiagonalSchwartz 2 n)

/-- Equality on compact joint tests supported off the coincidence locus. -/
theorem off (hm : RepresentsMoments μ M) (hn : RepresentsMoments η N)
    (he : ∀ i, read i μ = read i η) (n : ℕ) (l : Fin n → Fin 2)
    (f : QFTInfra.Foundation.Test 2 n) (_hf : HasCompactSupport ⇑f)
    (hs : Disjoint (tsupport ⇑f) (coincidenceLocus 2 n)) :
    M n l f = N n l f :=
  off_flat hm hn he n l f (VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint f hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate
end
