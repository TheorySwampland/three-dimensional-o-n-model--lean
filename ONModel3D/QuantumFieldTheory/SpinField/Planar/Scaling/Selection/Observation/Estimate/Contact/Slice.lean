module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Row
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Envelope

/-! Sum over the unrestricted center of the pair. The first power of
the test suffices here, since the second leg and its differences have
already been bounded in the relative coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Observation.Lattice (term)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ} (p : RealTest)

def size (p : RealTest) : ℝ := (∑' k, blockWeight k) * (2 ^ 4 * testSize p)

theorem size_nonneg : 0 ≤ size p :=
  mul_nonneg (tsum_nonneg fun k => (blockWeight_pos k).le)
    (mul_nonneg (by positivity) (apply_nonneg _ _))

theorem sample_sum (a : Spacing) :
    Summable (fun x => |p (latticePoint a.val x)|) ∧
    (∑' x, |p (latticePoint a.val x)|) ≤ (meshRadius a : ℝ) ^ 3 * size p := by
  have h (S : Finset Site) :
      (∑ x ∈ S, |p (latticePoint a.val x)|) ≤ (meshRadius a : ℝ) ^ 3 * size p := by
    refine (Finset.sum_le_sum fun x _ => abs_sample_le a x p).trans ?_
    rw [← Finset.sum_mul, size, ← mul_assoc ((meshRadius a : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (OrderedPhase.sum_tile_weight (meshRadius_pos a) S)
      (mul_nonneg (by positivity) (apply_nonneg _ _))
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) h,
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) h⟩

def portion (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (p : RealTest) (m : ℕ)
    (H : (Fin 2 → Site) → ℝ) : ℝ :=
  ∑' x, cut m (x 1 - x 0) * (weight ν a (fun _ => p) x * H x)

theorem summable_cut {F : (Fin 2 → Site) → ℝ} (h : Summable F) (m : ℕ) :
    Summable (fun x => cut m (x 1 - x 0) * F x) := by
  refine Summable.of_norm_bounded h.norm fun x => ?_
  rw [norm_mul, Real.norm_of_nonneg (cut_nonneg _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (cut_le _ _)

theorem portion_bound (hν : IsFreeBoundaryState betaChi ν) (a : Spacing)
    (H : (Fin 2 → Site) → ℝ) (G : Site → ℝ) (hs : Summable (fun x => weight ν a (fun _ => p) x * H x))
    (he : ∀ x, H x = G (x 1 - x 0)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |∑' d, cut m d * sample a p x d * G d| ≤ C * boxSum ν (2 * m + 1)) :
    |portion ν a p m H| ≤ size p * C * (boxSum ν (2 * m + 1) / boxSum ν (meshRadius a)) := by
  let W := fun z : Fin 2 → Site => cut m (z 1 - z 0) * (weight ν a (fun _ => p) z * H z)
  let A := amplitude ν (meshRadius a)
  let R := meshRadius a
  let D := boxSum ν (2 * m + 1)
  have hr : 0 ≤ D := (Threshold.boxSum_pos hν _).le
  have hw : Summable (W ∘ pairDisplacement) := pairDisplacement.summable_iff.mpr (summable_cut hs m)
  change |∑' z, W z| ≤ _
  rw [← pairDisplacement.tsum_eq W]
  change |∑' z, (W ∘ pairDisplacement) z| ≤ _
  rw [hw.tsum_prod, ← Real.norm_eq_abs]
  obtain ⟨hs', ht⟩ := sample_sum p a
  have hf (x : Site) : ‖∑' d, (W ∘ pairDisplacement) (x, d)‖ ≤
      A ^ 2 * (C * D) * |p (latticePoint a.val x)| := by
    have hx : (∑' d, (W ∘ pairDisplacement) (x, d)) = A ^ 2 * p (latticePoint a.val x) *
        ∑' d, cut m d * sample a p x d * G d := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro d
      simp only [Function.comp_apply, W, he, pairDisplacement, Equiv.coe_fn_mk, Matrix.cons_val_one,
        Matrix.cons_val_zero, add_sub_cancel_left, weight, Fin.prod_univ_two, sampleCoeff, sample, A]
      ring
    rw [hx, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), mul_right_comm (A ^ 2) (C * D)]
    exact mul_le_mul_of_nonneg_left (hb x) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  refine (tsum_of_norm_bounded (hs'.hasSum.mul_left (A ^ 2 * (C * D))) hf).trans
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
  have hN := (Threshold.boxSum_pos hν R).ne'
  have hu : A ^ 2 * ((R : ℝ) ^ 3 * boxSum ν R) = 1 :=
    amplitude_sq_mul (Threshold.twoPoint_nonneg hν) (meshRadius_pos a)
  change A ^ 2 * (C * D) * ((R : ℝ) ^ 3 * size p) = size p * C * (D / boxSum ν R)
  rw [← mul_div_assoc, eq_div_iff hN]
  calc
    _ = A ^ 2 * ((R : ℝ) ^ 3 * boxSum ν R) * (size p * C * D) := by ring
    _ = _ := by rw [hu, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
end
