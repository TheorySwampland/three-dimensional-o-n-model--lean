module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Vector

/-! # Local scalar structure and centering on both tensor channels -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Discrete (Raw Channel observable)
open Construction.Mesh.Grid (divergence_invariant divergence_centered)
open Critical.Interaction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} {B : ℝ} {U : Raw}

theorem support (hν : IsFreeBoundaryState betaChi ν) (hU : Construction.Mesh.Local ν U r B)
    (a : Spacing) (c : Channel) : DependsOn (observable a U c) (box (r+1) : Set Site) := by
  rcases c with j | ⟨i,j⟩
  · exact (Discrete.local_vector hν hU a j).dependsOn
  exact (((Discrete.local_entry hU i j).enlarge (Nat.le_succ _)).smul
    (a.val⁻¹ ^ 3)).dependsOn

theorem scalar (hν : IsFreeBoundaryState betaChi ν) (hU : Construction.Mesh.Local ν U r B)
    (hv : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (a : Spacing) (c : Channel) : IsScalarProbe (observable a U c) := by
  refine ⟨?_,⟨_,support hν hU a c⟩,?_⟩
  · rcases c with j | ⟨i,j⟩
    · exact Discrete.bounded_vector hv _ _
    exact (hv i j).smul _
  intro O σ τ he
  rcases c with j | ⟨i,j⟩
  · simp only [observable,Discrete.vector,Pi.smul_apply,divergence_invariant hU j O σ τ he]
  simp only [observable,Discrete.tensor,Pi.smul_apply,hU.invariant O σ τ he]

/-- A single coordinate reflection kills every off-diagonal expectation.
The three equal diagonal expectations add to zero. -/
theorem entry_zero (hν : IsFreeBoundaryState betaChi ν) (hU : Construction.Mesh.Local ν U r B)
    (i j : Fin 3) : (∫ σ, U σ i j ∂ν.toMeasure) = 0 := by
  have hc := (Threshold.reflected hν).1.cubic
  by_cases hij : i = j
  · subst j
    have he (j : Fin 3) : (∫ σ, U σ j j ∂ν.toMeasure) =
        ∫ σ, U σ i i ∂ν.toMeasure := by
      have h := integral_signedPermutation hc (Equiv.swap i j) (fun _ => true)
        (hU.measurable i i)
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun σ => ?_)) h
      rw [hU.cubic,Equiv.symm_swap,Equiv.swap_apply_left]
      norm_num [Stress.direction]
    have ht : (∑ j, ∫ σ, U σ j j ∂ν.toMeasure) = 0 := by
      rw [← integral_finsetSum _ (fun j _ => (hU.state j j).1.integrable (by norm_num))]
      have hz (σ) : ∑ j, U σ j j = 0 := hU.traceless σ
      simp only [hz,integral_zero]
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  have hi := integral_signedPermutation hc (Equiv.refl _) (fun k => decide (k = i))
    (hU.measurable i j)
  apply neg_eq_self.mp
  rw [← integral_neg]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun σ => ?_)) hi
  rw [hU.cubic]
  simp [Ne.symm hij,Stress.direction]

theorem centered (hν : IsFreeBoundaryState betaChi ν) (hU : Construction.Mesh.Local ν U r B)
    (a : Spacing) (c : Channel) : (∫ σ, observable a U c σ ∂ν.toMeasure) = 0 := by
  rcases c with j | ⟨i,j⟩
  · simp only [observable,Discrete.vector,Pi.smul_apply,smul_eq_mul,integral_const_mul,
      divergence_centered hν hU j (Threshold.reflected hν).1.cubic,mul_zero]
  simp only [observable,Discrete.tensor,Pi.smul_apply,smul_eq_mul,integral_const_mul,
    entry_zero hν hU,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
