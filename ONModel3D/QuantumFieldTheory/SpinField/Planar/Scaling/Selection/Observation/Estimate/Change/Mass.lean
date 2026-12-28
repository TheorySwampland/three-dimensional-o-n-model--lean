module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Bill

/-! # Recover the tensor itself at the same wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Stress (direction)
open Stress.Fixed.Construction.Mesh.Root (permuteCell)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {U V : Raw} {i j : Fin 3} {k : ℕ} {D : ℝ}

private theorem coord_price (hu : TensorData U) (hij : i ≠ j) (k : ℕ) :
    prediction (fun σ => U σ i i - U σ j j) k = prediction (scalar .diagonal U) k ∧
    prediction (fun σ => U σ i j) k = prediction (scalar .shear U) k := by
  let a := Equiv.swap i 0
  have ha : a i = 0 := Equiv.swap_apply_left _ _
  have hb : a j ≠ 0 := (a.injective.ne hij.symm).trans_eq ha
  let π := a.trans (Equiv.swap (a j) 1)
  have hi : π.symm 0 = i := π.symm_apply_eq.mpr (by
    rw [show π i = Equiv.swap (a j) 1 (a i) from rfl, ha,
      Equiv.swap_apply_of_ne_of_ne hb.symm (by decide : (0:Fin 3) ≠ 1)])
  have hj : π.symm 1 = j := π.symm_apply_eq.mpr (Equiv.swap_apply_left _ _).symm
  have h (p : Part) := prediction_signedPermutation (scalar p U) k π (fun _ => true)
  constructor
  · simpa only [scalar,contraction_diagonal_polarization,hu.cubic _ π,hi,hj,
      show direction true = 1 from rfl,Int.cast_one,one_mul] using! h .diagonal
  have hf (σ : SpinConfiguration 2) : (U σ i j + U σ j i) / 2 = U σ i j := by
    rw [(hu.symm σ).apply i j]
    ring
  simpa only [scalar,contraction_shear_polarization,hu.cubic _ π,hi,hj,hf,
    show direction true = 1 from rfl,Int.cast_one,one_mul] using! h .shear

theorem TensorData.value (hu : TensorData U)
    (hp : ∀ p, (k:ℝ)^3 * prediction (scalar p U) k ≤ D) (i j : Fin 3) :
    (k:ℝ)^3 * prediction (fun σ => U σ i j) k ≤ D := by
  by_cases he : i = j
  · subst j
    let f := fun (j : Fin 3) (σ : SpinConfiguration 2) => U σ i i - U σ j j
    have hb (j) : IsBoundedObservable (f j) := (hu.bounded i i).sub (hu.bounded j j)
    have hh (j) : (k:ℝ)^3 * prediction (f j) k ≤ D := by
      by_cases hij : i = j
      · subst j
        have hf : f i = 0 := by funext σ; simp [f]
        have hz : prediction (0:Observable) k = 0 := by
          simpa using prediction_smul (0:ℝ) (0:Observable) k
        rw [hf,hz,mul_zero]
        exact (mul_nonneg (by positivity) (prediction_nonneg ..)).trans (hp .diagonal)
      exact (congrArg ((k:ℝ)^3 * ·) (coord_price hu hij k).1).trans_le (hp .diagonal)
    have he : (fun σ => U σ i i) = (3:ℝ)⁻¹ • ∑ j, f j := by
      funext σ
      have ht : ∑ j, U σ j j = 0 := hu.trace σ
      simp [f,Finset.sum_sub_distrib,ht]
    rw [he,prediction_smul,abs_of_pos (by norm_num : 0 < (3:ℝ)⁻¹),mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (prediction_finsetSum_le k f hb Finset.univ) (by positivity)) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hh j
    exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (3:ℝ)⁻¹)).trans_eq (by simp)
  exact (congrArg ((k:ℝ)^3 * ·) (coord_price hu he k).2).trans_le (hp .shear)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
