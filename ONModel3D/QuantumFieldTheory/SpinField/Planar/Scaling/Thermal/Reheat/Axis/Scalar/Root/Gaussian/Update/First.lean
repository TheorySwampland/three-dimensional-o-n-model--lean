module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Array

/-! Summing the zeroth and first coefficients of an anchored
thermal array. The inversion reverses every first coefficient
without any spatial regularity assumption on an observable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.ArrayBound

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open Contact (ScalarTest)

local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {r p : ℕ} {V : Site → Observable} {L : ℝ}
    (h : ArrayBound b r V p L)

include h

theorem continuous_size : Continuous (size r V) :=
  continuous_finsetSum _ fun u hu => (h.localize u hu).continuous.abs

theorem total_test : ScalarTest (box r) (total r V) := by
  constructor
  · rw [show total r V = fun σ => ∑ u ∈ box r, V u σ by
      funext σ
      rw [total,Finset.sum_apply]]
    exact continuous_finsetSum _ fun u hu => (h.localize u hu).continuous
  · intro O σ
    simp only [total,Finset.sum_apply]
    exact Finset.sum_congr rfl fun u hu => (h.localize u hu).invariant O σ
  intro σ τ he
  simp only [total,Finset.sum_apply]
  exact Finset.sum_congr rfl fun u hu => (h.localize u hu).support he

theorem total_bound {μ : Grid.Law} (hμ : Input b r μ) :
    lpNorm (total r V) p μ.toMeasure ≤ L := by
  have hi : MemLp (size r V) p μ.toMeasure :=
    h.continuous_size.memLp_of_hasCompactSupport (.of_compactSpace _)
  refine (lpNorm_mono_real hi ?_).trans (h.cost μ hμ)
  intro σ
  rw [total,Finset.sum_apply,Real.norm_eq_abs]
  exact Finset.abs_sum_le_sum_abs _ _

theorem first_test (i : Fin 3) : ScalarTest (box r) (first r V i) := by
  constructor
  · rw [show first r V i = fun σ => ∑ u ∈ box r, (u i : ℝ) * V u σ by
      funext σ
      simp only [first,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]]
    exact continuous_finsetSum _ fun u hu => (h.localize u hu).continuous.const_mul _
  · intro O σ
    simp only [first,Finset.sum_apply,Pi.smul_apply]
    exact Finset.sum_congr rfl fun u hu => congrArg ((u i : ℝ) • ·) ((h.localize u hu).invariant O σ)
  intro σ τ he
  simp only [first,Finset.sum_apply,Pi.smul_apply]
  exact Finset.sum_congr rfl fun u hu => congrArg ((u i : ℝ) • ·) ((h.localize u hu).support he)

theorem first_bound {μ : Grid.Law} (hμ : Input b r μ) (i : Fin 3) :
    lpNorm (first r V i) p μ.toMeasure ≤ r * L := by
  have hi : MemLp (size r V) p μ.toMeasure :=
    h.continuous_size.memLp_of_hasCompactSupport (.of_compactSpace _)
  refine (lpNorm_mono_real (hi.const_smul (r:ℝ)) ?_).trans ?_
  · intro σ
    simp only [first,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,size,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    have hl := abs_le.mpr (Displacement.coord_le hu i)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (abs_nonneg _)
  rw [lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h.cost μ hμ) (Nat.cast_nonneg _)

theorem first_odd (i : Fin 3) (σ : Ω) :
    first r V i (σ ∘ Neg.neg) = -first r V i σ := by
  simp only [first,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_equiv (Equiv.neg Site) ?_ ?_
  · intro u
    change u ∈ box r ↔ -u ∈ box r
    simp only [Critical.mem_box_norm,norm_neg]
  · intro u hu
    change -((u i : ℝ) * V u σ) = (((-u) i : ℤ) : ℝ) * V (-u) (σ ∘ Neg.neg)
    rw [h.reflect u hu,Pi.neg_apply,Int.cast_neg,neg_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.ArrayBound
