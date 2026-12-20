module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform relative error for the sparse overlap at fixed intensity.
Each normalized signal has size at most 1/R and there are at most R³
sites. This estimate also applies to block averages of the signals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

variable {I : Type*} [Fintype I] {a R t : ℝ}

private theorem log_gap {z : ℝ} (hz : |z| ≤ 1/2) :
    0 ≤ z - Real.log (1+z) ∧ z - Real.log (1+z) ≤ 2 * z^2 := by
  have hp : 0 < 1+z := by linarith only [(abs_le.mp hz).1]
  refine ⟨by linarith only [Real.log_le_sub_one_of_pos hp], ?_⟩
  calc
    _ ≤ z - (1 - (1+z)⁻¹) := sub_le_sub_left (Real.one_sub_inv_le_log_of_pos hp) _
    _ = (1+z)⁻¹ * z^2 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((inv_le_iff_one_le_mul₀ hp).mpr (by linarith only [(abs_le.mp hz).1])) (sq_nonneg _)

theorem prod_relative_error (z : I → ℝ) (hz : ∀ i, |z i| ≤ 1/2) :
    |(∏ i, (1 + z i)) / Real.exp (∑ i, z i) - 1| ≤ 2 * ∑ i, (z i)^2 := by
  let d := ∑ i, (z i - Real.log (1 + z i))
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => (log_gap (hz i)).1
  have hu : d ≤ 2 * ∑ i, (z i)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (log_gap (hz i)).2
  have he : Real.exp (-d) = (∏ i, (1+z i)) / Real.exp (∑ i, z i) := by
    unfold d
    rw [Finset.sum_sub_distrib, neg_sub, Real.exp_sub, Real.exp_sum]
    exact congrArg (· / Real.exp (∑ i, z i)) (Finset.prod_congr rfl fun i _ =>
      Real.exp_log (by linarith only [(abs_le.mp (hz i)).1]))
  rw [← he, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)))]
  exact le_trans (by linarith only [Real.add_one_le_exp (-d)]) hu

theorem intensity_nonneg (ha : a ∈ Set.Ioo 0 1) (t : ℝ) : 0 ≤ intensity t a :=
  div_nonneg (sq_nonneg _) (mul_nonneg ha.1.le (sub_nonneg.mpr ha.2.le))

theorem prod_overlap_error {d : ℝ} (hd : 0 ≤ d) (hR : 0 < R)
    (hc : (Fintype.card I : ℝ) ≤ R^3) (hlarge : 2 * d ≤ R^2)
    {u v : I → ℝ} (hu : ∀ i, |u i| ≤ R⁻¹) (hv : ∀ i, |v i| ≤ R⁻¹) :
    |(∏ i, (1 + d * (u i * v i))) / Real.exp (d * ∑ i, u i * v i) - 1| ≤ 2 * d^2 / R := by
  let z (i : I) := d * (u i * v i)
  have hz (i : I) : |z i| ≤ d / R^2 := by
    rw [show z i = d * (u i * v i) from rfl, abs_mul, abs_mul, abs_of_nonneg hd,
      div_eq_mul_inv, ← inv_pow, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hu i) (hv i) (abs_nonneg _) (inv_nonneg.mpr hR.le)) hd
  have hsmall : d / R^2 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hsum : (∑ i, (z i)^2) ≤ d^2 / R := by
    calc
      _ ≤ ∑ _i : I, (d / R^2)^2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
      _ = (Fintype.card I : ℝ) * (d / R^2)^2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ R^3 * (d / R^2)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by field_simp
  rw [Finset.mul_sum, mul_div_assoc]
  exact (prod_relative_error z fun i => (hz i).trans hsmall).trans
    (mul_le_mul_of_nonneg_left hsum (by norm_num))

variable [DecidableEq I]

theorem sum_density_mul_density_error (ha : a ∈ Set.Ioo 0 1) (hR : 0 < R)
    (hc : (Fintype.card I : ℝ) ≤ R^3) (hlarge : 2 * intensity t a ≤ R^2)
    {u v : I → ℝ} (hu : ∀ i, |u i| ≤ R⁻¹) (hv : ∀ i, |v i| ≤ R⁻¹) :
    |(∑ ω, recordWeight (t^2 / R^2) (fun _ => a) ω * density a R u ω * density a R v ω) /
      Real.exp (intensity t a * ∑ i, u i * v i) - 1| ≤ 2 * (intensity t a)^2 / R := by
  rw [sum_density_mul_density ha hR]
  exact prod_overlap_error (intensity_nonneg ha _) hR hc hlarge hu hv

/-- A bound uniform in the raw success probabilities and in the reference
probability a when a and 1-a are at least η. -/
theorem signal_overlap_error {η : ℝ} (hη : 0 < η) (ha : a ∈ Set.Icc η (1-η))
    (hR : 0 < R) (hc : (Fintype.card I : ℝ) ≤ R^3) (hlarge : 2 * (t^2 / η^2) ≤ R^2)
    {P Q : I → ℝ} (hP : ∀ i, P i ∈ Set.Icc 0 1) (hQ : ∀ i, Q i ∈ Set.Icc 0 1) :
    |(∑ ω, recordWeight (t^2 / R^2) (fun _ => a) ω *
        density a R (signal a R P) ω * density a R (signal a R Q) ω) /
      Real.exp (intensity t a * ∑ i, signal a R P i * signal a R Q i) - 1| ≤
        2 * (t^2 / η^2)^2 / R := by
  have ha' : a ∈ Set.Ioo 0 1 := ⟨hη.trans_le ha.1, by linarith only [ha.2,hη]⟩
  have hd : intensity t a ≤ t^2 / η^2 := by
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    rw [sq]
    exact mul_le_mul ha.1 (by linarith only [ha.2]) hη.le ha'.1.le
  have ha₀ : a ∈ Set.Icc 0 1 := ⟨ha'.1.le,ha'.2.le⟩
  exact (sum_density_mul_density_error ha' hR hc
    ((mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)).trans hlarge)
    (abs_signal_le ha₀ hR hP) (abs_signal_le ha₀ hR hQ)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (intensity_nonneg ha' _) hd 2) (by norm_num)) hR.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
