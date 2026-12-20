module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Word
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The finite lowering operator in embedding/polynomial.md, lines 33–51.
Each rank-one summand reads the appended word and writes the original
word. The adjoint exchanges these two injections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open QuantumFieldTheory.SpinField.Critical.Tail
open scoped Classical InnerProductSpace

section Coordinates

variable {I W : Type} [Fintype I] [Fintype W] (f g : W ↪ I) (a : W → ℝ)

def pairMap : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
  ∑ w, a w • InnerProductSpace.rankOne ℝ
    (EuclideanSpace.single (g w) 1) (EuclideanSpace.single (f w) 1)

private theorem pairMap_inner (x y : EuclideanSpace ℝ I) :
    ⟪pairMap f g a x,y⟫_ℝ = ∑ w, a w * x (f w) * y (g w) := by
  simp [pairMap,sum_apply,smul_apply,sum_inner,real_inner_smul_left,
    EuclideanSpace.inner_single_left,mul_assoc]

private theorem pairMap_coord (x : EuclideanSpace ℝ I) (i : I) :
    pairMap f g a x i = ∑ w, a w * x (f w) * (EuclideanSpace.single i (1 : ℝ)) (g w) := by
  simpa only [EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul]
    using pairMap_inner f g a x (EuclideanSpace.single i 1)

private theorem pairMap_apply (x : EuclideanSpace ℝ I) (w : W) :
    pairMap f g a x (g w) = a w * x (f w) := by
  rw [pairMap_coord,Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
  · simp
  intro v _ hv
  rw [PiLp.single_eq_of_ne _ (g.injective.ne hv),mul_zero]

private theorem pairMap_zero (x : EuclideanSpace ℝ I) {i : I} (hi : i ∉ Set.range g) :
    pairMap f g a x i = 0 := by
  rw [pairMap_coord]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [PiLp.single_eq_of_ne _ (show g w ≠ i from fun e => hi ⟨w,e⟩),mul_zero]

private theorem pairMap_norm_sq (x : EuclideanSpace ℝ I) :
    ‖pairMap f g a x‖^2 = ∑ w, (a w * x (f w))^2 := by
  rw [← real_inner_self_eq_norm_sq,pairMap_inner]
  simp only [pairMap_apply,sq]

private theorem adjoint_pairMap :
    ContinuousLinearMap.adjoint (pairMap f g a) = pairMap g f a := by
  simp [pairMap]

end Coordinates

variable {J : Type} [Fintype J] {d : ℕ} (β : ℝ) (p : Fin d → J) (M : ℕ)

def lower : EuclideanSpace ℝ (Layer.Index J (M+d)) →L[ℝ]
    EuclideanSpace ℝ (Layer.Index J (M+d)) :=
  pairMap («prefix» p M) (includeWord d M)
    (fun w => Layer.coefficient β w.1.val / Layer.coefficient β (w.1.val+d))

theorem lower_apply_includeWord (x : EuclideanSpace ℝ (Layer.Index J (M+d)))
    (w : Layer.Index J M) :
    lower β p M x (includeWord d M w) =
      Layer.coefficient β w.1.val / Layer.coefficient β (w.1.val+d) * x («prefix» p M w) :=
  pairMap_apply _ _ _ x w

theorem lower_apply_of_notMem (x : EuclideanSpace ℝ (Layer.Index J (M+d)))
    {u : Layer.Index J (M+d)} (hu : u ∉ Set.range (includeWord (J := J) d M)) :
    lower β p M x u = 0 :=
  pairMap_zero _ _ _ x hu

theorem lower_inner (x y : EuclideanSpace ℝ (Layer.Index J (M+d))) :
    ⟪lower β p M x,y⟫_ℝ = ∑ w : Layer.Index J M,
      Layer.coefficient β w.1.val / Layer.coefficient β (w.1.val+d) *
        x («prefix» p M w) * y (includeWord d M w) :=
  pairMap_inner _ _ _ x y

theorem lower_norm_sq (x : EuclideanSpace ℝ (Layer.Index J (M+d))) :
    ‖lower β p M x‖^2 = ∑ w : Layer.Index J M,
      (Layer.coefficient β w.1.val / Layer.coefficient β (w.1.val+d) * x («prefix» p M w))^2 :=
  pairMap_norm_sq _ _ _ x

theorem adjoint_norm_sq (x : EuclideanSpace ℝ (Layer.Index J (M+d))) :
    ‖ContinuousLinearMap.adjoint (lower β p M) x‖^2 = ∑ w : Layer.Index J M,
      (Layer.coefficient β w.1.val / Layer.coefficient β (w.1.val+d) *
        x (includeWord d M w))^2 := by
  rw [lower,adjoint_pairMap,pairMap_norm_sq]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
