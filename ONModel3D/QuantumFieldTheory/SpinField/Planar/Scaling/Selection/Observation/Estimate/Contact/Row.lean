module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Cut

/-! Contact estimates in one row of the two-point array. Move the
difference from the covariance onto the test and the relative cutoff.
Both resulting terms are bounded by the susceptibility of the enlarged
box, with a constant independent of the integer contact radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement renaming step → axis
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : Spacing} {m : ℕ} {L : ℝ}
    (p : RealTest)

def sample (a : Spacing) (p : RealTest) (x d : Site) : ℝ := p (latticePoint a.val (x + d))

def row (m : ℕ) (a : Spacing) (p : RealTest) (x : Site) (i : Fin 3) (d : Site) : ℝ :=
  flux m i d * sample a p x d

def unit : Spacing := ⟨1, zero_lt_one⟩

theorem row_finite (hm : 0 < m) (a : Spacing) (x : Site) (i : Fin 3) :
    (Function.support (row m a p x i)).Finite := by
  apply (box (2 * m)).finite_toSet.subset
  intro d hd
  by_contra hn
  exact hd (by simp [row, flux, cut_zero hm hn])

theorem diff_zero (hm : 0 < m) (a : Spacing) (x : Site) (i : Fin 3)
    {d : Site} (hd : d ∉ box (2 * m + 1)) :
    Discrete.diff unit i (row m a p x i) d = 0 := by
  obtain ⟨h₁, h₂⟩ := inactive hm hd i
  simp [Discrete.diff, row, flux, h₁, h₂]

theorem sample_abs (a : Spacing) (x d : Site) :
    |sample a p x d| ≤ SchwartzMap.seminorm ℝ 0 0 p :=
  (Real.norm_eq_abs _).symm.trans_le (SchwartzMap.norm_le_seminorm ℝ p _)

theorem diff_bound (hm : 0 < m) (ha : a.val * m ≤ 1) (hL : 0 < L)
    (hl : ∀ u v : Point 2, ‖p u - p v‖ ≤ L * ‖u - v‖) (x d : Site) (i : Fin 3) :
    |Discrete.diff unit i (row m a p x i) d| ≤ 4 * SchwartzMap.seminorm ℝ 0 0 p + 2 * L := by
  let y := d + axis i
  let z := d - axis i
  have hs : |sample a p x y - sample a p x z| ≤ L * (a.val * 2) := by
    rw [← Real.norm_eq_abs, sample, sample]
    refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    rw [← dist_eq_norm, dist_sample_site, dist_add_left, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (neighbors d i) a.property.le
  have he : Discrete.diff unit i (row m a p x i) d =
      (1 / 2 : ℝ) * ((flux m i y - flux m i z) * sample a p x y +
        flux m i z * (sample a p x y - sample a p x z)) := by
    simp only [Discrete.diff, unit, inv_one, row, y, z]
    ring
  rw [he, abs_mul, abs_of_pos one_half_pos]
  have hu : |(flux m i y - flux m i z) * sample a p x y| ≤
      8 * SchwartzMap.seminorm ℝ 0 0 p := by
    rw [abs_mul]
    exact mul_le_mul (flux_difference hm d i) (sample_abs p _ _ _) (abs_nonneg _) (by norm_num)
  have hv : |flux m i z * (sample a p x y - sample a p x z)| ≤ 4 * L := by
    rw [abs_mul]
    refine (mul_le_mul (flux_abs hm i z) hs (abs_nonneg _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ha hL.le]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hu hv))
    one_half_pos.le).trans_eq (by ring)

theorem row_bound (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m) (ha : a.val * m ≤ 1)
    (hL : 0 < L) (hl : ∀ u v : Point 2, ‖p u - p v‖ ≤ L * ‖u - v‖) (x : Site) (i : Fin 3) :
    |∑' d, cut m d * sample a p x d * derivative ν i d| ≤
      (4 * SchwartzMap.seminorm ℝ 0 0 p + 2 * L) * boxSum ν (2 * m + 1) := by
  have hs := Discrete.shift_sum unit i (row_finite p hm a x i) (pair ν)
  have he : (∑' d, cut m d * sample a p x d * derivative ν i d) =
      ∑' d, row m a p x i d * Discrete.diff unit i (pair ν) d := by
    refine tsum_congr fun d => ?_
    simp only [Discrete.diff, unit, inv_one, row, derivative, flux]
    ring
  rw [he, ← abs_neg, ← hs.tsum_eq, tsum_eq_sum (s := box (2 * m + 1)) (fun d hd => by
    rw [diff_zero p hm a x i hd, zero_mul]), boxSum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul, abs_of_nonneg (pair_nonneg hν d)]
  have hb := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) p
  exact mul_le_mul (diff_bound p hm ha hL hl x d i) (pair_le hν d)
    (pair_nonneg hν d) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
end
