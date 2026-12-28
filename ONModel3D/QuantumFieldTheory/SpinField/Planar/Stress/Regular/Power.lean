module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Triple
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Row
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Summing two nearby arms

After recentering at one marked site, use cells of width proportional
to the inverse marked distance. Even the cells touching the marked site
are bounded by the integral of a single locally integrable power.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open Thermal.Dose (arm arm_nonneg)
open WallGate (Cost)

namespace SmallWindow

variable {C p : ℝ}

open QFTInfra.Foundation (Point)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def cutoff (R : ℕ) (x : Site) : ℕ := max (closeRadius R x) 1

theorem cutoff_le (R : ℕ+) (x : Site) : cutoff R.val x ≤ R.val :=
  max_le ((closeRadius_le _ _).trans (Nat.div_le_self _ _)) R.pos

private theorem twice_floor_bound (m : ℕ) :
    (m : ℝ) ≤ 3 * ((max (m / 2) 1 : ℕ) : ℝ) := by
  exact_mod_cast (show m ≤ 3 * max (m / 2) 1 by omega)

private theorem cutoff_gap (R : ℕ+) (x : Site) (L : ℕ)
    (hx : ‖x‖ ≤ ((L : ℝ) + 1) * R.val) :
    ‖x‖ + 1 ≤ (6 * ((L : ℝ) + 2)) * (cutoff R.val x : ℝ) := by
  have hR : (1 : ℝ) ≤ R.val := by exact_mod_cast R.pos
  unfold cutoff closeRadius
  rcases le_total (R.val / 2) (⌊‖x‖⌋₊ / 2) with ht | ht
  · rw [min_eq_left ht]
    calc
      ‖x‖ + 1 ≤ ((L : ℝ) + 2) * R.val := by linarith only [hx, hR]
      _ ≤ ((L : ℝ) + 2) * (3 * ((max (R.val / 2) 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (twice_floor_bound R.val) (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ ((max (R.val / 2) 1 : ℕ) : ℝ) by positivity,
          show 0 ≤ (L : ℝ) * ((max (R.val / 2) 1 : ℕ) : ℝ) by positivity]
  rw [min_eq_right ht]
  have hu : (1 : ℝ) ≤ ((max (⌊‖x‖⌋₊ / 2) 1 : ℕ) : ℝ) := by
    exact_mod_cast le_max_right (⌊‖x‖⌋₊ / 2) 1
  have hv := Nat.lt_floor_add_one ‖x‖
  have hw := twice_floor_bound ⌊‖x‖⌋₊
  linarith only [hu, hv, hw, mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (zero_le_one.trans hu)]

private theorem power_volume {a b : Spacing} {u H : ℝ}
    (hu : 0 < u) (he : a.val = H * u * b.val)
    (p : ℝ) (Y : Finset Site) (f : Site → ℝ) :
    a.val ^ 3 * (∑ i ∈ Y, f i) = (H ^ 3 * u ^ (3 - p)) *
      (b.val ^ 3 * ∑ i ∈ Y, u ^ p * f i) := by
  have hm : u ^ (3 - p) * u ^ p = u ^ (3 : ℕ) := by
    rw [← Real.rpow_add hu, sub_add_cancel]
    norm_num
  rw [he, mul_pow, mul_pow, ← Finset.mul_sum, ← hm]
  ring

private theorem power_scaled {s u d : ℝ} (hu : 0 < u) (hd : 0 < d)
    (he : u * d ≤ s) (hp : 0 < p) : u ^ p * s ^ (-p) ≤ d ^ (-p) := by
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (mul_pos hu hd) he (neg_nonpos.mpr hp.le))
    (Real.rpow_nonneg hu.le p)).trans_eq ?_
  rw [Real.mul_rpow hu.le hd.le, ← mul_assoc, ← Real.rpow_add hu,
    add_neg_cancel, Real.rpow_zero, one_mul]

theorem cutoff_power_sum (hp : 0 < p) (hp' : p < 3) (L : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ a : Spacing, ∀ R : ℕ+, ∀ x ∈ box R.val,
      ∀ Y ⊆ box (L * R.val),
      a.val ^ 3 * (∑ y ∈ Y, (a.val * (cutoff R.val (x - y) : ℝ)) ^ (-p)) ≤
        J * (a.val * (R.val : ℝ)) ^ (3 - p) := by
  let D := Metric.closedBall (0 : Point 2) ((1 : ℝ) + 1)
  let B (v : Point 2) := ‖v‖ ^ (-p)
  have hi : IntegrableOn B D := by
    have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    refine LocallyIntegrable.integrableOn_isCompact ?_ (isCompact_closedBall _ _)
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := p) (by omega)
      (by simpa [hdim]) (Eventually.of_forall fun v => ?_)
      (Measurable.aestronglyMeasurable (by unfold B; fun_prop))
    dsimp only [B]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  let H := 6 * ((L : ℝ) + 2)
  have hH : 1 ≤ H := by unfold H; linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hH₀ := one_pos.trans_le hH
  let J := max 1 (∫ v in D, B v)
  have hJ : 0 < J := one_pos.trans_le (le_max_left _ _)
  refine ⟨H ^ 3 * J, by positivity, ?_⟩
  intro a R x hx Y hY
  have hR : (1 : ℝ) ≤ R.val := by exact_mod_cast R.pos
  have hR₀ := one_pos.trans_le hR
  let u := a.val * (R.val : ℝ)
  have hu : 0 < u := mul_pos a.property hR₀
  let b : Spacing := ⟨(H * (R.val : ℝ))⁻¹, inv_pos.mpr (mul_pos hH₀ hR₀)⟩
  have hb : b.val ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hH hR)
  have he : a.val = H * u * b.val := by
    change a.val = H * (a.val * (R.val : ℝ)) * (H * (R.val : ℝ))⁻¹
    field_simp
  have hg (y) (hy : y ∈ Y) : u * (b.val * (‖y - x‖ + 1)) ≤
      a.val * (cutoff R.val (x - y) : ℝ) := by
    have ht : ‖x - y‖ ≤ ((L : ℝ) + 1) * R.val := by
      refine (norm_sub_le _ _).trans ((add_le_add (mem_box_norm.mp hx)
        (mem_box_norm.mp (hY hy))).trans_eq ?_)
      rw [Nat.cast_mul]
      ring
    rw [norm_sub_rev y x]
    have hl := mul_le_mul_of_nonneg_left (cutoff_gap R (x - y) L ht)
      (mul_nonneg hu.le b.property.le)
    rw [← mul_assoc]
    exact hl.trans_eq (by rw [he]; unfold H; ring)
  have hs (y) (hy : y ∈ Y) : b.val * ‖y - x‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ hu
    rw [mul_one]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) b.property.le) hu.le).trans
      ((hg y hy).trans ?_)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cutoff_le R _)) a.property.le
  rw [power_volume hu he p, mul_right_comm (H ^ 3) J]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (Real.rpow_nonneg hu.le _))
  refine le_trans (row_cell hb hs _ hi (fun v => Real.rpow_nonneg (norm_nonneg v) _) ?_)
    (le_max_right _ _)
  intro y hy v hv hv'
  change Collision.cell b v = y - x at hv
  have hr := Collision.rounded_dist b v
  rw [Collision.rounded, hv, dist_comm, dist_eq_norm] at hr
  have hm := norm_le_norm_sub_add v (latticePoint b.val (y - x))
  rw [norm_sample_site] at hm
  have ht : ‖v‖ ≤ b.val * (‖y - x‖ + 1) := by linarith only [hm, hr]
  exact power_scaled hu (norm_pos_iff.mpr hv')
    ((mul_le_mul_of_nonneg_left ht hu.le).trans (hg y hy)) hp

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
