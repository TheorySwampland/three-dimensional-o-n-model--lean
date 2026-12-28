module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Pair

/-! Simultaneous error for the two readings in the reference ratio.
Only the probe is truncated. The transported spin moment and the
absolute sampling masses are the original ones. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical NonGaussian MeasureTheory
open Observation.Lattice (term value)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (p : RealTest)

theorem mass_le (ν : ProbabilityMeasure (SpinConfiguration 2)) (a s : Spacing) (l : Fin 2 → Fin 2) :
    ∑' x, |term ν a l (fun _ : Fin 2 => truncate s p) x| ≤ ∑' x, |term ν a l (fun _ => p) x| := by
  refine (summable_term _ _ _ _).abs.tsum_le_tsum (fun x => ?_) (summable_term _ _ _ _).abs
  simp only [term, abs_mul, Finset.abs_prod]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
  rw [sampleCoeff, sampleCoeff, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa only [Real.norm_eq_abs] using
    dominated s p (ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint a.val (x j))

theorem reference_error (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a s : Spacing, a.val ≤ 1 →
      |value ν a (fun _ => 0) (fun _ : Fin 2 => p) -
        value ν a (fun _ => 0) (fun _ : Fin 2 => truncate s p)| ≤ C * s.val ∧
      |transported ν a (fun _ => 0) (fun _ : Fin 2 => p) -
        transported ν a (fun _ => 0) (fun _ : Fin 2 => truncate s p)| ≤ C * s.val := by
  obtain ⟨B, hB, hb⟩ := truncate_error p
  obtain ⟨D, hD, hd⟩ := stencil_error p
  obtain ⟨K, hK, hk⟩ := stencil_bound p
  let E := envelopeConstant ^ 2
  let P := testSize p
  have hE : 0 ≤ E := sq_nonneg _
  have hP : 0 ≤ P := apply_nonneg _ _
  let Y := 2 * E * B * P
  let W := 2 * (E * D * P + E * B * K)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  refine ⟨Y + W, add_nonneg hY hW, fun a s ha => ?_⟩
  have hs : 0 < s.val := s.property
  let q := truncate s p
  have hq : testSize q ≤ P := size_le s p
  have hm {x y z : ℝ} (hx : testSize (q - p) ≤ x) (hy : testSize q ≤ y) (hz : 0 ≤ z) :
      z * testSize (q - p) * testSize q ≤ z * x * y :=
    mul_le_mul (mul_le_mul_of_nonneg_left hx hz) hy (apply_nonneg _ _)
      (mul_nonneg hz ((apply_nonneg _ _).trans hx))
  constructor
  · have hv (f : RealTest) :
        value ν a (fun _ => 0) (fun _ : Fin 2 => f) = covariance ν a f f := by
      unfold covariance
      congr 1
      funext j
      fin_cases j <;> rfl
    rw [hv, hv, abs_sub_comm]
    refine (covariance_compare a hν q q p p).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hW) hs.le))
    exact (add_le_add (hm (hb s) hq hE) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hb s) hE) hP)).trans_eq (by unfold Y; ring)
  · rw [transported_pair a hν, transported_pair a hν, abs_sub_comm, ← mul_sub, abs_mul, abs_two]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hY) hs.le)
    refine (mul_le_mul_of_nonneg_left (covariance_compare a hν (stencil a q) q (stencil a p) p)
      zero_le_two).trans ?_
    have hv := mul_le_mul (mul_le_mul_of_nonneg_left (hd a s ha) hE) hq
      (apply_nonneg _ _) (mul_nonneg hE (mul_nonneg hD hs.le))
    have hw := mul_le_mul (mul_le_mul_of_nonneg_left (hb s) hE) (hk a ha)
      (apply_nonneg _ _) (mul_nonneg hE (mul_nonneg hB hs.le))
    exact (mul_le_mul_of_nonneg_left (add_le_add hv hw) zero_le_two).trans_eq (by unfold W; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
