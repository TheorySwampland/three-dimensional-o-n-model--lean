module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Invariance
public import UniqueCFT.Entropy.Loop.Time
import UniqueCFT.Entropy.Loop.Small
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Shoulder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The disk and strip terms on the measured spin plane

The same strip ceiling is used in the disk remainder and in the
pair term. The comparison at radius one fixes the intercept of the
linear lower bound on the whole logarithmic axis. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound

open MeasureTheory Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry.SingleWing (intercept disk_lower)
open Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

include hν

theorem pair : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, pairLog (entropy ν) t ∈ Set.Icc 0 K := by
  obtain ⟨_, _, hc, hd, hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have hb := (Plane.box hν).buffered hc hd hw
  have hx := Tube.bound hs hb ((Plane.box hν).separated hd hw)
  obtain ⟨K, hK, hk⟩ := Probe.Straight.strip_bound hs hx
  exact ⟨K, hK, fun t => ⟨Tube.nonneg hs hb t, hk t⟩⟩

theorem estimate_of (h : ∃ C d : ℝ, DiskExterior (entropy ν) C d) :
    ∃ b K U : ℝ, LogEstimate (entropy ν) b K U := by
  obtain ⟨C, d, he⟩ := h
  obtain ⟨K, hK, hk⟩ := pair hν
  obtain ⟨_, _, hc, hd, hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have hb := (Plane.box hν).buffered hc hd hw
  have hsup := hb.rate_bddAbove hs.submod hs.translate hs.nonneg hs.site hs.empty
  have hp : 0 ≤ stripCeiling (entropy ν) :=
    (stripRate_nonneg hs.submod hs.translate hs.nonneg hs.site zero_le_one).trans
      (le_csSup hsup (Set.mem_image_of_mem _ (Set.mem_Ioi.mpr zero_lt_one)))
  let R := max 1 (4*d)
  refine ⟨_, K, max (141*C/4) (π*R^2 * entropy ν {0}), hs, hK, fun t => (hk t).2, ?_⟩
  intro t
  rcases le_total R (exp t) with ht | ht
  · exact le_max_of_le_left (he.diskRemainder_le hs (Plane.box hν).exterior ht)
  apply le_max_of_le_right
  unfold diskLog diskRemainder
  have hdisk := diskCost_increment_bound hs.site (le_refl (0:ℝ)) (exp_pos t).le
  rw [zero_add, diskCost_zero hs.empty, sub_zero] at hdisk
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos t).le ht 2) pi_pos.le) (hs.nonneg {0})
  linarith only [hm, (le_abs_self _).trans hdisk,
    mul_nonneg (mul_nonneg pi_pos.le hp) (exp_pos t).le]

theorem disk_of (h : ∃ C d : ℝ, DiskExterior (entropy ν) C d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |diskLog (entropy ν) t| ≤ C*(1+|t|) := by
  obtain ⟨_, K, U, hl⟩ := estimate_of hν h
  let D := intercept (entropy ν) K 1
  let C := |U| + |D| + π*K
  have hK := hl.constant
  have hC : 0 ≤ C := by unfold C; positivity
  have hU : |U| ≤ C := (le_add_of_nonneg_right (abs_nonneg D)).trans
    (le_add_of_nonneg_right (mul_nonneg pi_pos.le hK))
  have hD : D ≤ C := (le_abs_self D).trans ((le_add_of_nonneg_left (abs_nonneg U)).trans
    (le_add_of_nonneg_right (mul_nonneg pi_pos.le hK)))
  refine ⟨C, hC, fun t => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hs := disk_lower hl (s := 1) zero_lt_one (c := 1) (by norm_num) t
    rw [log_one, add_zero] at hs
    refine le_trans (neg_le_neg ?_) hs
    exact (add_le_add hD (mul_le_mul_of_nonneg_right
        (show π*K ≤ C from le_add_of_nonneg_left (by positivity)) (abs_nonneg t))).trans_eq
      (by rw [mul_add, mul_one])
  exact (hl.disk t).trans (((le_abs_self U).trans hU).trans
    (le_mul_of_one_le_right hC (le_add_of_nonneg_right (abs_nonneg t))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound
end
