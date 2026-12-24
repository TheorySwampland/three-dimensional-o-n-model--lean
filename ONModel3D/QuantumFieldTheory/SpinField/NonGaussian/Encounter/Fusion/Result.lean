module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Fusion.Average
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Uniform single-site fusion bound from large-charge/encounter.md (7).
Only the ordinary susceptibility needs a comparison across scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {R : ℕ}

/-- Enlarge the unnormalized magnetic window before translating its legs. -/
theorem variance_triple_le (hν : IsFreeBoundaryState β ν) (hR : 1 ≤ R) :
    Charge.variance ν (3*R) ≤
      (216 * 36 * Critical.slidingConstant) * Charge.variance ν R := by
  have hx := Threshold.boxSum_pos hν R
  have hC := Critical.slidingConstant_pos
  have hr : 0 < R := hR
  have hv : ((R : ℝ)+1)^3 * boxSum ν R ≤ Charge.variance ν R := by
    rw [Charge.variance_eq hν]
    linarith only [(Mesh.input_of_free hν).boxVariance_lower R]
  have hsum : boxSum ν (6*R) ≤ 36 * Critical.slidingConstant * boxSum ν R := by
    have h := Threshold.boxSum_scale hν hr (show R ≤ 6*R by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    refine ((div_le_iff₀ (by positivity)).mp h).trans_eq ?_
    field_simp
    ring
  have hcard : ((box (3*R)).card : ℝ) ≤ 216 * ((R : ℝ)+1)^3 := by
    rw [Pressure.box_card, show (216 : ℝ) = 6^3 by norm_num, ← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left (show 2*(3*R)+1 ≤ 6*(R+1) by omega) 3
  have hrow (x : Site) (hx' : x ∈ box (3*R)) :
      ∑ y ∈ box (3*R), spinTwoPoint ν (y-x) ≤ boxSum ν (6*R) := by
    apply Critical.sum_spinTwoPoint_le (Mesh.input_of_free hν).positive.twoPoint_nonneg
    intro y hy
    apply (Pressure.box_mem_iff _ _).mpr
    intro i
    have h₁ := (Pressure.box_mem_iff _ _).mp hx' i
    have h₂ := (Pressure.box_mem_iff _ _).mp hy i
    rw [Pi.sub_apply]
    omega
  rw [Charge.variance_eq_sum hν]
  refine (Finset.sum_le_card_nsmul _ _ _ hrow).trans ?_
  rw [nsmul_eq_mul]
  calc
    _ ≤ 216 * ((R : ℝ)+1)^3 * (36 * Critical.slidingConstant * boxSum ν R) :=
      mul_le_mul hcard hsum (Threshold.boxSum_pos hν _).le (by positivity)
    _ = (216 * 36 * Critical.slidingConstant) * (((R : ℝ)+1)^3 * boxSum ν R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

theorem total_fourth_le (hν : IsFreeBoundaryState β ν) (n : ℕ) :
    (∫ σ, ‖Charge.total n σ‖^4 ∂ν.toMeasure) ≤ 2 * (Charge.variance ν n)^2 := by
  have hv := Charge.variance_pos hν n
  have hg := Charge.gap_nonneg hν n
  rw [Charge.gap, Charge.integral_window_fourth hν] at hg
  exact (div_le_iff₀ (by positivity)).mp (by linarith only [hg])

/-- The constant is independent of the box, the observation site and
any record or regularity conditions on the second harmonic. -/
theorem fusion_sq_le (hν : IsFreeBoundaryState β ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 1 ≤ R → ∀ x ∈ box R,
      Charge.fusion ν R x ^ 2 ≤ K * (Charge.mass ν R / (box R).card) := by
  let A := 216 * 36 * Critical.slidingConstant
  have hA : 0 < A := by
    have h := Critical.slidingConstant_pos
    unfold A
    positivity
  refine ⟨27 * 2 * A^2, by positivity, ?_⟩
  intro R hR x hx
  let D := box (R/2)
  have hd : 0 < (D.card : ℝ) := by unfold D; rw [Pressure.box_card]; positivity
  have hN : 0 < ((box R).card : ℝ) := by rw [Pressure.box_card]; positivity
  have hv := Charge.variance_pos hν R
  have hdif (y : Site) (hy : y ∈ D) (z : Site) (hz : z ∈ D) : y - z ∈ box R := by
    apply (Pressure.box_mem_iff _ _).mpr
    intro i
    have h₁ := (Pressure.box_mem_iff _ _).mp hy i
    have h₂ := (Pressure.box_mem_iff _ _).mp hz i
    rw [Pi.sub_apply]
    omega
  have hh : (D.card : ℝ) * rawFusion ν R x ≤ ∑ y ∈ D, rawFusion ν (3*R) y := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := D) fun _ hy => rawFusion_translate_le hν hx hy
  have h4 : (∫ σ, ‖Charge.total (3*R) σ‖^4 ∂ν.toMeasure) ≤
      2 * (A * Charge.variance ν R)^2 :=
    (total_fourth_le hν _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Charge.variance_pos hν _).le (variance_triple_le hν hR) 2)
        (by norm_num))
  have hmain : (D.card : ℝ) * rawFusion ν R x ^ 2 ≤
      Charge.mass ν R * (2 * (A * Charge.variance ν R)^2) := by
    apply le_of_mul_le_mul_left _ hd
    calc
      _ = ((D.card : ℝ) * rawFusion ν R x)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hd.le (rawFusion_nonneg hν R x)) hh 2
      _ ≤ _ := sum_rawFusion_sq_le hν (3*R) D
      _ ≤ (D.card : ℝ) * Charge.mass ν R * (2 * (A * Charge.variance ν R)^2) :=
        mul_le_mul (secondTotal_sq_le hν hdif) h4
          (integral_nonneg fun _ => by positivity) (mul_nonneg hd.le (Charge.mass_pos hν R).le)
      _ = _ := by ring
  have hcard : ((box R).card : ℝ) ≤ 27 * D.card := by
    unfold D
    rw [Pressure.box_card, Pressure.box_card, Nat.cast_pow, Nat.cast_pow,
      show (27 : ℝ) = 3^3 by norm_num, ← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left (show 2*R+1 ≤ 3*(2*(R/2)+1) by omega) 3
  rw [fusion_eq_div hν, div_pow, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hv) hN]
  linarith only [hmain, mul_le_mul_of_nonneg_left hcard (sq_nonneg (rawFusion ν R x))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
