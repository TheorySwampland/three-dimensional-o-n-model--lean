module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Convert a normalized centered direction to the spatial and tail
hypotheses for a source perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}

open Interpolate (Controlled)
open Source.Expansion (Series)

variable {n : ℕ} {x y c : Point 2} {L H : ℝ}


theorem decay_le (y : Point 2) : decay y ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (depth_one y) (by norm_num)

theorem far (hL : 1 ≤ L) (hy : 2*(depth x*L*depth c)^4 ≤ ‖y‖) :
    1/32 * decay (y-c) ≤ ‖y‖^(-(17/4:ℝ)) := by
  have hc := depth_one c
  have hu : depth c ≤ (depth x*L*depth c)^4 :=
    (le_mul_of_one_le_left (depth_pos c).le
      (one_le_mul_of_one_le_of_one_le (depth_one x) hL)).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (depth_one x) hL) hc) (by norm_num))
  have hp : 0 < ‖y‖ := by linarith only [hy,hu,hc]
  have hh : ‖y‖ ≤ 2*depth (y-c) := by
    unfold depth at *
    linarith only [norm_sub_norm_le y c,hy,hu]
  have hd := rpow_le_rpow_of_nonpos hp hh (by norm_num : -(17/4:ℝ) ≤ 0)
  rw [mul_rpow (by norm_num) (depth_pos _).le] at hd
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (decay_pos _).le) hd
  rw [show (1:ℝ)/32 = 2^(-(5:ℝ)) by rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2)]; norm_num]
  exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)

theorem Grade.accept (h : Grade w c d (1/32)) (hf : 0 < w.f) (hL : 1 ≤ L)
    (hp : 0 ≤ input w d) (x : Point 2) : Accept w L c x d := by
  have hb (y : Point 2) : |input w d y| ≤ 1/32 :=
    (h.bound y).trans (mul_le_of_le_one_right (by norm_num) (decay_le _))
  refine ⟨⟨?_,fun y => (hb y).trans (by norm_num),?_,?_,?_⟩,hp,?_,?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact (cut_compact hf) fun y hy =>
      subset_tsupport _ (show cut w.f y ≠ 0 from fun he => hy (by simp [input,he]))
  · intro z y
    rcases le_total (dist z y) 1 with hd|hd
    · exact (h.local_bound y z hd).trans (mul_le_of_le_one_left
        (rpow_nonneg dist_nonneg _) ((mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/32)
          (decay_le _)).trans (by norm_num)))
    exact (abs_sub ..).trans ((add_le_add (hb z) (hb y)).trans
      ((by norm_num : (1:ℝ)/32+1/32 ≤ 1).trans (one_le_rpow hd (by norm_num))))
  · intro y hy
    exact (le_abs_self _).trans ((h.bound y).trans (far hL hy))
  · intro y hy z hz
    exact (h.local_bound y z hz).trans (mul_le_mul_of_nonneg_right (far hL hy)
      (rpow_nonneg dist_nonneg _))
  · intro y
    refine (le_abs_self _).trans ((h.bound y).trans ((mul_le_of_le_one_left
      (decay_pos _).le (by norm_num)).trans ?_))
    have hv := rpow_le_rpow_of_exponent_le (depth_one (y-c))
      (by norm_num : -(17/4:ℝ) ≤ -4)
    rw [show depth (y-c)^(-(4:ℝ)) = (depth (y-c)^4)⁻¹ by
      rw [rpow_neg (depth_pos _).le]; norm_num] at hv
    exact hv
  intro y
  exact (h.counter y).trans (mul_le_of_le_one_left (rpow_nonneg (depth_pos _).le _)
    (by norm_num))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
