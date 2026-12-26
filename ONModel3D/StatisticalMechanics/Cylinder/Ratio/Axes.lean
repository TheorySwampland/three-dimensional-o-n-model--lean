module

public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Turn
import Mathlib.Tactic

/-! The sum and difference of the two layers, divided by the square root of two, are independent standard Gaussian coordinates under the reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Mehler Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {I : Type}

def scale : ℝ := (√2)⁻¹

theorem scale_sq : scale ^ 2 = (2 : ℝ)⁻¹ := by
  rw [scale, inv_pow, Real.sq_sqrt (by norm_num)]

def axes (p : Mehler.Pair I) : Mehler.Pair I :=
  (scale • p.1 + scale • p.2, -(scale • p.1) + scale • p.2)

theorem axes_injective (I : Type) : Function.Injective (axes (I := I)) := by
  let f (p : Mehler.Pair I) : Mehler.Pair I :=
    (scale • (p.1 - p.2), scale • (p.1 + p.2))
  have h : Function.LeftInverse f axes := by
    intro p
    apply Prod.ext <;> funext i <;>
      simp only [f, axes, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    · linear_combination 2 * (p.1 i) * scale_sq
    · linear_combination 2 * (p.2 i) * scale_sq
  exact h.injective

theorem scale_unit : ‖(⟨scale, -scale⟩ : ℂ)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_mk, neg_mul_neg, ← sq, scale_sq]
  norm_num

theorem axes_preserving (I : Type) [Fintype I] :
    MeasurePreserving axes ((ν I).prod (ν I)) ((ν I).prod (ν I)) := by
  classical
  let e : ((I ⊕ I) → ℝ) ≃ᵐ Mehler.Pair I :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)
  have he : MeasurePreserving e (ν (I ⊕ I)) ((ν I).prod (ν I)) :=
    measurePreserving_sumPiEquivProdPi (fun _ => gaussianReal 0 1)
  let z : ℂ := ⟨scale, -scale⟩
  let Q := Mehler.rotation (1 : Matrix I I ℝ) z
  have hQ : Qᵀ * Q = 1 :=
    rotation_orthogonal (G := (1 : Matrix I I ℝ)) (by simp) scale_unit
  have h : axes = e ∘ Q.mulVec ∘ e.symm := by
    funext p
    have hp : e.symm p = Sum.elim p.1 p.2 := by
      funext i
      cases i <;> rfl
    rw [Function.comp_apply, Function.comp_apply, hp]
    unfold Q
    rw [Mehler.rotation_apply, Matrix.one_mulVec, Matrix.one_mulVec]
    simp only [z, neg_smul, sub_neg_eq_add]
    rfl
  rw [h]
  exact he.comp ((orthogonal hQ).comp (he.symm _))

theorem axes_embedding (I : Type) [Fintype I] : MeasurableEmbedding (axes (I := I)) :=
  (axes_preserving I).measurable.measurableEmbedding (axes_injective I)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio
end
