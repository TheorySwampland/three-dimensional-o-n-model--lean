module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Window
import Mathlib.Order.Filter.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subtract the intrinsic one-leg reading before the angular limit

The one-leg value is affine in the inverse diameter. The remaining
arcsine budget is proportional to the inverse diameter, so its product
with the square root of the diameter tends to zero. Fatou then gives
zero lower limit for almost every fixed future tip.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Axis

open Filter Set MeasureTheory UniqueCFT.Geometry.Cone
open scoped Real Topology ENNReal

/-- The exact one-leg generator on the diamond with tips at -a and b. -/
def baseline (e d c a b : ℝ) := (a * b * e + (b - a) * d - c) / (a + b)

private def scaled (a Y : ℝ) (g : ℝ → ℝ) (b : ℝ) :=
  Real.sqrt (a + Y) * (g b * Real.sqrt (a + Y) / (π * (a + b) * Real.sqrt (b - Y)))

variable {a Y e : ℝ} {F : ℝ → ℝ}

private theorem ray (h : Rigid.Smearing (fun u => F (u - a)) (a + Y) e) (d c : ℝ) :
    let g := fun b => F b - baseline e d c a b
    IntegrableOn (scaled a Y g) (Ioi Y) ∧
      (∫ b in Ioi Y, scaled a Y g b) ≤ (Y ^ 2 * e - 2 * Y * d + c) /
        (2 * Real.sqrt (a + Y)) := by
  have ht := h.positive
  let B := Rigid.average fun p => F ((a + Y) / p - a)
  have hav : AverageAt (fun u => F (u - a)) (a + Y) B := ⟨h.bound.1, rfl⟩
  have hh := hav.sub (average_affine ht (a * e + d) (-(a ^ 2 * e + 2 * a * d + c)))
  let g := fun b => F b - baseline e d c a b
  let R := Y ^ 2 * e - 2 * Y * d + c
  have hm : Rigid.AtMost (fun p => g ((a + Y) / p - a)) (R / (2 * (a + Y))) := by
    let f := fun p => F ((a + Y) / p - a) -
      (a * e + d + -(a ^ 2 * e + 2 * a * d + c) / ((a + Y) / p))
    have hb : Rigid.AtMost f
        (B - (a * e + d + -(a ^ 2 * e + 2 * a * d + c) / (2 * (a + Y)))) :=
      ⟨hh.1, hh.2.le⟩
    refine hb.congr ?_ ?_
    · intro p hp
      have hv := div_pos ht hp.1
      dsimp only [f, g, baseline]
      rw [add_sub_cancel]
      generalize (a + Y) / p = v at hv ⊢
      field_simp
      ring
    · have hB : B ≤ (a + Y) * e / 2 := h.bound.2
      refine (sub_le_sub hB le_rfl).trans_eq ?_
      unfold R
      field_simp
      ring
  obtain ⟨hi, he⟩ := hm.ray ht
  refine ⟨hi.const_mul _, ?_⟩
  dsimp only [scaled]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans_eq ?_
  have hp := Real.sqrt_pos.mpr ht
  unfold R
  field_simp
  rw [Real.sq_sqrt ht.le]

private theorem compare_scaled {b : ℝ} (hb : Y < b) (ht : 0 < a + Y)
    (ha : b - 2 * Y ≤ a) {g : ℝ → ℝ} (hg : 0 ≤ g b) :
    ENNReal.ofReal (g b) ≤ ENNReal.ofReal (2 * π * Real.sqrt (b - Y)) *
      ENNReal.ofReal (scaled a Y g b) := by
  have hr := Real.sqrt_pos.mpr (sub_pos.mpr hb)
  have hp : 0 < a + b := by linarith
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold scaled
  field_simp
  rw [Real.sq_sqrt ht.le]
  nlinarith only [hg, mul_le_mul_of_nonneg_right ha hg]

/-- The lower limit at fixed b vanishes along the given sequence. The
choice of a near-minimizing subsequence may depend on b. -/
theorem angle_zero {a : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {d c : ℝ}
    (ha : Tendsto a atTop atTop)
    (h : ∀ n, Rigid.Smearing (fun u => F n (u - a n)) (a n + Y) e)
    (hl : ∀ n b, Y < b → baseline e d c (a n) b ≤ F n b) :
    ∀ᵐ b ∂volume.restrict (Ioi Y),
      liminf (fun n => ENNReal.ofReal (F n b - baseline e d c (a n) b)) atTop = 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioi Y)
  let g := fun n b => F n b - baseline e d c (a n) b
  let G := fun n b => ENNReal.ofReal (scaled (a n) Y (g n) b)
  have hi (n) : Integrable (scaled (a n) Y (g n)) μ := (ray (h n) d c).1
  have hm (n) : AEMeasurable (G n) μ := (hi n).aemeasurable.ennreal_ofReal
  have hs : ∀ᵐ b ∂μ, Y < b := ae_restrict_mem measurableSet_Ioi
  have hn (n) : 0 ≤ᵐ[μ] scaled (a n) Y (g n) := by
    filter_upwards [hs] with b hb
    have hp : 0 < a n + b := by linarith [(h n).positive]
    have hg : 0 ≤ g n b := sub_nonneg.mpr (hl n b hb)
    change 0 ≤ scaled (a n) Y (g n) b
    unfold scaled
    positivity
  have ht : Tendsto (fun n => (Y ^ 2 * e - 2 * Y * d + c) /
      (2 * Real.sqrt (a n + Y))) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop ((Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ Y ha)).const_mul_atTop two_pos)
  have hz : (∫⁻ b, liminf (fun n => G n b) atTop ∂μ) = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine (lintegral_liminf_le' (u := atTop) hm).trans ?_
    refine le_trans (liminf_le_liminf ?_) ((ENNReal.tendsto_ofReal ht).liminf_eq.trans
      ENNReal.ofReal_zero).le
    filter_upwards with n
    exact (ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (ray (h n) d c).2)
  have hz' := (lintegral_eq_zero_iff' (AEMeasurable.liminf hm)).mp hz
  filter_upwards [hs, hz'] with b hb he
  change liminf (fun n => G n b) atTop = 0 at he
  have hc : (fun n => ENNReal.ofReal (g n b)) ≤ᶠ[atTop]
      fun n => ENNReal.ofReal (2 * π * Real.sqrt (b - Y)) * G n b := by
    filter_upwards [ha.eventually (eventually_ge_atTop (b - 2 * Y))] with n hn
    exact compare_scaled (g := g n) hb (h n).positive hn (sub_nonneg.mpr (hl n b hb))
  have hlim := liminf_le_liminf hc
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top, he, mul_zero] at hlim
  exact nonpos_iff_eq_zero.mp hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Axis
end
