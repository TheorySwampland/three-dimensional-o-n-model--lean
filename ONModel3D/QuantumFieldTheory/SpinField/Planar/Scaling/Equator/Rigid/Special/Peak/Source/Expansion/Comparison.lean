module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Counter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a positive source the projected difference at each
endpoint is small. The scalar uses the exact shortening price
and the magnetic correction uses the opened point price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Pricing Rate PositiveSource)
open Equator.Quiet.Profile.Price (Paid)
open Critical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame}
    {a l r v d B C q x D σ : ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {f ω : Point 2 → ℝ} {z : Site}

def opening (P : Pricing ν B) (D : ℝ) := D*B*(P.opening + P.crossing)

theorem point_error (h : F.Ready P r) (hd : r ≤ d)
    (hf : PositiveSource f B) (hσ : σ ≤ 1) (hD : 0 ≤ D)
    (hc : |F.correction v z ω/a| ≤ D * r^(-(1:ℝ))) :
    Paid (F.region z d) (F.site f) (actual F a v z ω f - corrected F a v r z ω f)
      (opening P D * r^(σ/2)) := by
  have hr := h.positive
  have hp := add_pos P.opening_pos P.crossing_pos
  have hB := (hf.range 0).1.trans (hf.range 0).2
  have hu := (h.paid_opened hf z).extend (F.region_mono z hd)
  rw [actual_eq,corrected,sub_sub_sub_cancel_left,← smul_sub]
  refine (hu.symm.smul _).mono ?_
  rw [abs_mul,abs_of_nonneg (hf.range _).1]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hc (hf.range _).2 (hf.range _).1 (by positivity))
    (by positivity : 0 ≤ (P.opening+P.crossing)*r^(3/2:ℝ))).trans ?_
  have he : r^(-(1:ℝ))*r^(3/2:ℝ) ≤ r^(σ/2) := by
    rw [← rpow_add hr]
    exact rpow_le_rpow_of_exponent_ge hr (by linarith only [h.small]) (by linarith only [hσ])
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he
    (by unfold opening; positivity : 0 ≤ opening P D))
  unfold opening
  ring

def wallCharge (P : Pricing ν B) (T : Rate ν) (C K H σ D : ℝ) :=
  2*|Equator.Quiet.Profile.Insertion.Short.scalar P T C +
    Equator.Quiet.Profile.Insertion.Short.fee P T C K H σ| + |B * P.magnetic| * D

theorem full_le (P : Pricing ν B) (T : Rate ν) (C K H σ : ℝ)
    (hD : 0 ≤ D) (hd : d ∈ Ioc (0:ℝ) 1) {b : ℝ} (hb : b ∈ Ioc 0 d) :
    Cloud.fullCost P T C K H σ d (D*b^(-(1:ℝ))) ≤
      wallCharge P T C K H σ D * b^(-(4:ℝ)) := by
  have hr := hb.1
  have hu := hb.2.trans hd.2
  rw [Cloud.fullCost,wallCharge,add_mul]
  refine add_le_add ?_ ?_
  · have he : Cloud.wall d ≤ 2*b^(-(4:ℝ)) := by
      unfold Cloud.wall
      rw [two_mul]
      exact add_le_add (rpow_le_rpow_of_nonpos hr hb.2 (by norm_num))
        (one_le_rpow_of_pos_of_le_one_of_nonpos hr hu (by norm_num))
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have he : b^(-(1:ℝ))*d^(-(3/4:ℝ)) ≤ b^(-(4:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr hb.2
      (by norm_num : -(3/4:ℝ) ≤ 0)) (rpow_pos_of_pos hr (-(1:ℝ))).le).trans ?_
    rw [← rpow_add hr]
    exact rpow_le_rpow_of_exponent_ge hr hu (by norm_num)
  rw [← mul_assoc _ D,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg (abs_nonneg _) hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
