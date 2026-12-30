module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A weaker longitudinal background suffices for the pressure bound.
In the torque difference the original background contributes with
nonpositive sign. Only the added source needs a transverse estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open Stress.Fixed.Construction.WallGate Stress.Fixed.Gap.Screen
open Positive.Plane
open StatisticalMechanics.LayerBridge

variable {V E : Type} [Fintype V] [Fintype E]
    (x y : E → V) {J : E → ℝ} {a w b d : V → ℝ}

theorem torque_reduced (hJ : 0 ≤ J) (hw : 0 ≤ w) (ha : w ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi/2)) :
    torque x y J (a+d) b t - torque x y J a b t ≤
      Real.exp (2 * Angle.cross x y J (w+d) b) * transfer x y J (w+d) b d := by
  have he : horizontal (a+d) b t = horizontal a b t + d := by
    unfold horizontal
    abel
  have he' : horizontal (a+d) b t = horizontal (w+d) b t + (a-w) := by
    unfold horizontal
    abel
  rw [torque,torque,← Finset.sum_sub_distrib,transfer,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm := Y_anti x y hJ (horizontal_nonneg (hw.trans ha) hb ht)
    (vertical_nonneg hb ht) hd i
  have hr := Y_anti x y hJ (horizontal_nonneg (add_nonneg hw hd) hb ht)
    (vertical_nonneg hb ht) (sub_nonneg.mpr ha) i
  rw [← he] at hm
  rw [← he'] at hr
  have hu := hr.trans (M_upper x y hJ (add_nonneg hw hd) hb
    (turnZ_cost x y hJ (add_nonneg hw hd) hb ht) i)
  rw [Pi.add_apply,add_mul,mul_left_comm _ (d i)]
  exact sub_le_iff_le_add.mpr
    ((add_le_add (mul_le_mul_of_nonneg_left hm (hw.trans ha i))
      (mul_le_mul_of_nonneg_left hu (hd i))).trans_eq (add_comm _ _))

theorem mixed_reduced (hJ : 0 ≤ J) (hw : 0 ≤ w) (ha : w ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    Z x y J (a+d+b) 0 * Z x y J a 0 ≤
      Real.exp (Real.pi/2 * (Real.exp (2 * Angle.cross x y J (w+d) b) *
        transfer x y J (w+d) b d)) * Z x y J (a+d) 0 * Z x y J (a+b) 0 := by
  let q := Real.exp (2 * Angle.cross x y J (w+d) b) * transfer x y J (w+d) b d
  let F (t : ℝ) := Real.log (turnZ x y J (a+d) b t) - Real.log (turnZ x y J a b t) + t*q
  have hf (t : ℝ) : HasDerivAt F
      (-torque x y J (a+d) b t - -torque x y J a b t + q) t := by
    have h := ((log_turn_derivative x y J (a+d) b t).sub
      (log_turn_derivative x y J a b t)).add ((hasDerivAt_id' t).mul_const q)
    rw [one_mul] at h
    exact h
  have hm : MonotoneOn F (Set.Icc 0 (Real.pi/2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt) ?_
    intro t ht
    have h : torque x y J (a+d) b t - torque x y J a b t ≤ q :=
      torque_reduced x y hJ hw ha hb hd (interior_subset ht)
    linarith only [h]
  have hπ : 0 ≤ Real.pi/2 := by positivity
  have h := hm (Set.left_mem_Icc.mpr hπ) (Set.right_mem_Icc.mpr hπ) hπ
  simp only [F,turnZ_zero,turnZ_half,zero_mul,add_zero] at h
  have hp := log_orthogonal x y hJ (hw.trans ha) hb hd
  rw [← Real.log_le_log_iff (mul_pos (Z_pos _ _ _ _ _) (Z_pos _ _ _ _ _))
    (mul_pos (mul_pos (Real.exp_pos _) (Z_pos _ _ _ _ _)) (Z_pos _ _ _ _ _)),
    Real.log_mul (Z_pos _ _ _ _ _).ne' (Z_pos _ _ _ _ _).ne',
    Real.log_mul (mul_pos (Real.exp_pos _) (Z_pos _ _ _ _ _)).ne' (Z_pos _ _ _ _ _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Z_pos _ _ _ _ _).ne',Real.log_exp]
  unfold q at h
  linarith only [h,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
