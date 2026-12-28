module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor

/-! # Absolute sample masses in the reciprocal mesh normalization -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Speed (spacing)
open Equator.Peak.Wall (terminal)
open Construction.Response (mesh mesh_val)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {t : ℝ}

theorem terminal_pos (ht : 0 ≤ t) : 0 < terminal t :=
  (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr ht)

theorem radius_eq (ht : 0 ≤ t) : meshRadius (spacing t) = terminal t := by
  simp only [meshRadius,spacing,Real.exp_neg,inv_inv]
  exact max_eq_right (terminal_pos ht)

theorem unit_eq (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t) :
    (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (terminal t))).val *
      Singular.unit ν (spacing t) = 1 := by
  have hn := terminal_pos ht
  have hm : meshRadius (mesh (terminal t)) = terminal t := by
    simp only [meshRadius,mesh_val hn,inv_inv,Nat.floor_natCast,max_eq_right (show 1 ≤ _ from hn)]
  change amplitude ν (meshRadius (mesh (terminal t))) / (mesh (terminal t)).val^3 * _ = _
  rw [hm,mesh_val hn,inv_pow,div_inv_eq_mul,mul_right_comm]
  have he := Singular.cancel_unit hν (spacing t)
  rw [radius_eq ht] at he
  exact he

theorem word_mass (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t)
    (f : Fin n → RealTest) (X : Finset (Fin n → Site)) :
    ∑ x ∈ X, |weight ν (spacing t) f x /
      (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (terminal t))).val ^ n| ≤
      ∏ j, Contact.size (f j) := by
  let b := varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (terminal t))
  have he : b.val⁻¹ = Singular.unit ν (spacing t) :=
    inv_eq_of_mul_eq_one_right (unit_eq hν ht)
  unfold b at he
  simp only [div_eq_mul_inv,← inv_pow,he,abs_mul,abs_of_nonneg
    (pow_nonneg (Singular.unit_pos hν (spacing t)).le n)]
  exact Singular.unit_mass hν (spacing t) f X

theorem pair_mass (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t) (s : Spacing)
    (p : RealTest) (q : ℕ) (X : Finset (Fin 2 → Site)) :
    ∑ x ∈ X, |Tail.pairWeight ν (spacing t) s p q x /
      (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (terminal t))).val ^ 2| ≤
      ∏ _ : Fin 2, Contact.size p := by
  refine le_trans ?_ (word_mass hν ht (fun _ => p) X)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_div,abs_div,Tail.pairWeight,abs_mul,abs_of_nonneg (Contact.retained_nonneg _ _)]
  refine div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
    (Contact.retained_le ..)).trans ?_) (abs_nonneg _)
  simp only [weight,Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
  rw [sampleCoeff,sampleCoeff,abs_mul,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hv := Tail.dominated s p
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint (spacing t).val (x j))
  simpa only [Real.norm_eq_abs] using hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
