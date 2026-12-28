module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rotate

/-! # Control all nine entries from two central derivatives -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh (Local)
open Stress.Fixed.Construction.Mesh.Grid (Law Input Controlled)
open Displacement
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open Stress.Fixed.Construction.Mesh
open Displacement renaming central → derivative
open QFTInfra.LatticeMaximalCorrelation (shift_smul shift_sub shift_add shift_zero)

/-- Algebraic and pointwise information used on the final prediction
wall, after the local comparison is finished. -/
structure TensorData (U : Raw) : Prop where
  cubic : CubicTensor U
  trace : ∀ σ, (U σ).trace = 0
  symm : ∀ σ, (U σ).IsSymm
  bounded : ∀ i j, IsBoundedObservable (fun σ => U σ i j)

variable {U V : Raw} {i j : Fin 3} {k : ℕ} {D : ℝ}

theorem TensorData.sub (hu : TensorData U) (hv : TensorData V) : TensorData (U-V) where
  cubic σ π s i j := by
    simp only [Pi.sub_apply,Matrix.sub_apply,hu.cubic σ,hv.cubic σ,mul_sub]
  trace σ := by rw [Pi.sub_apply,Matrix.trace_sub,hu.trace,hv.trace,sub_zero]
  symm σ := (hu.symm σ).sub (hv.symm σ)
  bounded i j := (hu.bounded i j).sub (hv.bounded i j)

private theorem TensorData.diagonal (hu : TensorData U) (i : Fin 3) :
    derivative i (fun σ => U σ i i) = (3 : ℝ)⁻¹ •
      ∑ j, derivative i (fun σ => U σ i i - U σ j j) := by
  have he (σ : SpinConfiguration 2) : ∑ j, U σ j j = 0 := hu.trace σ
  funext σ
  simp only [derivative, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply,
    move,Function.comp_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, he,
    Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem TensorData.entry (hu : TensorData U)
    (hp : ∀ p, (k:ℝ)^4 * prediction (derivative 0 (scalar p U)) k ≤ D) (i j : Fin 3) :
    (k:ℝ)^4 * prediction (derivative i (fun σ => U σ i j)) k ≤ D := by
  by_cases he : i = j
  · subst j
    let f := fun j => derivative i (fun σ => U σ i i - U σ j j)
    have hb (j) : IsBoundedObservable (f j) :=
      central_bounded ((hu.bounded i i).sub (hu.bounded j j)) _
    have hh (j) : (k:ℝ)^4 * prediction (f j) k ≤ D := by
      by_cases hij : i = j
      · subst j
        have hf : f i = 0 := by funext σ; simp [f,derivative,move]
        have hz : prediction (0:Observable) k = 0 := by
          simpa using prediction_smul (0:ℝ) (0:Observable) k
        rw [hf,hz,mul_zero]
        exact (mul_nonneg (by positivity) (prediction_nonneg ..)).trans (hp .diagonal)
      exact (congrArg ((k:ℝ)^4 * ·) (pair_price hu.cubic hij hu.symm k).1).trans_le (hp .diagonal)
    rw [hu.diagonal i, prediction_smul,abs_of_pos (by norm_num : 0 < (3:ℝ)⁻¹),mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (prediction_finsetSum_le k f hb Finset.univ) (by positivity)) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hh j
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (3:ℝ)⁻¹)).trans_eq ?_
    simp
  exact (congrArg ((k:ℝ)^4 * ·) (pair_price hu.cubic he hu.symm k).2).trans_le (hp .shear)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
