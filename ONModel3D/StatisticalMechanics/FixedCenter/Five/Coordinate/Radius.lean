module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Axis
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Clip
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Velocity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic

/-! Inverse radius coordinates and their derivatives on the full axis. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open Set

def radius (b d : ℝ) : ℝ → ℝ := Function.invFunOn (axis b d) (Ioo 0 d)

def speed (b d z : ℝ) : ℝ := phi b d (radius b d z)

def accel (b d z : ℝ) : ℝ := phiD b d (radius b d z) * speed b d z

variable {b d x : ℝ}

theorem radius_mem (hb : 0 < b) (hd : 0 < d) (z : ℝ) : radius b d z ∈ Ioo 0 d :=
  Function.invFunOn_mem (exists_axis_eq hb hd z)

theorem axis_radius (hb : 0 < b) (hd : 0 < d) (z : ℝ) : axis b d (radius b d z) = z :=
  Function.invFunOn_eq (exists_axis_eq hb hd z)

theorem radius_axis (hb : 0 < b) (hx : x ∈ Ioo 0 d) : radius b d (axis b d x) = x :=
  (strictMonoOn_axis hb).injOn.leftInvOn_invFunOn hx

theorem radius_zero (hb : 0 < b) (hd : 0 < d) : radius b d 0 = d / 2 := by
  simpa only [axis_half] using radius_axis hb (half_mem hd)

theorem radius_neg (hb : 0 < b) (hd : 0 < d) (z : ℝ) :
    radius b d (-z) = d - radius b d z := by
  obtain ⟨hl, hr⟩ := radius_mem hb hd z
  have he := radius_axis hb (show d - radius b d z ∈ Ioo 0 d from
    ⟨sub_pos.mpr hr, sub_lt_self _ hl⟩)
  rwa [axis_reflect, axis_radius hb hd] at he

theorem strictMono_radius (hb : 0 < b) (hd : 0 < d) : StrictMono (radius b d) := by
  intro x y h
  apply ((strictMonoOn_axis hb).lt_iff_lt (radius_mem hb hd x) (radius_mem hb hd y)).mp
  rwa [axis_radius hb hd, axis_radius hb hd]

theorem lipschitz_radius (hb : 0 < b) (hd : 0 < d) : LipschitzWith 1 (radius b d) := by
  have hle (s t : ℝ) (h : t ≤ s) : radius b d s - radius b d t ≤ s - t := by
    have he := axis_sub_le hb (radius_mem hb hd t) (radius_mem hb hd s)
      ((strictMono_radius hb hd).monotone h)
    rwa [axis_radius hb hd, axis_radius hb hd] at he
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr ((strictMono_radius hb hd).monotone h))]
    exact hle _ _ h
  rw [abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr ((strictMono_radius hb hd).monotone h))]
  exact hle _ _ h

theorem speed_axis (hb : 0 < b) (hx : x ∈ Ioo 0 d) :
    speed b d (axis b d x) = phi b d x := by rw [speed, radius_axis hb hx]

theorem speed_neg (hb : 0 < b) (hd : 0 < d) (z : ℝ) :
    speed b d (-z) = speed b d z := by rw [speed, radius_neg hb hd, phi_reflect, speed]

theorem speed_pos (hb : 0 < b) (hd : 0 < d) (z : ℝ) : 0 < speed b d z :=
  phi_pos hb (radius_mem hb hd z)

theorem speed_le_one (hb : 0 < b) (hd : 0 < d) (z : ℝ) : speed b d z ≤ 1 :=
  phi_le_one hb (Ioo_subset_Icc_self (radius_mem hb hd z))

theorem abs_speed_le (hb : 0 < b) (hd : 0 < d) (z : ℝ) : |speed b d z| ≤ 1 := by
  rw [abs_of_pos (speed_pos hb hd z)]
  exact speed_le_one hb hd z

theorem abs_accel_le (hb : 0 < b) (hd : 0 < d) (z : ℝ) : |accel b d z| ≤ scale b := by
  rw [accel, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_speed_le hb hd z)).trans
    (abs_phiD_le hb (Ioo_subset_Icc_self (radius_mem hb hd z)))

theorem hasDerivAt_radius (hb : 0 < b) (hd : 0 < d) (z : ℝ) :
    HasDerivAt (radius b d) (speed b d z) z := by
  have h := HasDerivAt.of_local_left_inverse
    (lipschitz_radius hb hd).continuous.continuousAt
    (hasDerivAt_axis hb (radius_mem hb hd z)) (inv_ne_zero (speed_pos hb hd z).ne')
    (Filter.Eventually.of_forall (axis_radius hb hd))
  rwa [inv_inv] at h

theorem hasDerivAt_speed (hb : 0 < b) (hd : 0 < d) (z : ℝ) :
    HasDerivAt (speed b d) (accel b d z) z :=
  (hasDerivAt_phi b d (radius b d z)).comp z (hasDerivAt_radius hb hd z)

theorem continuous_speed (hb : 0 < b) (hd : 0 < d) : Continuous (speed b d) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_speed hb hd z).continuousAt

theorem chart {ι : Type*} {d : ι → ℝ} (hb : 0 < b) (hd : ∀ i, 0 < d i) :
    Linear.Chart (radius b ∘ d) (speed b ∘ d) (accel b ∘ d) (scale b) where
  nonneg := (scale_pos hb).le
  first i := hasDerivAt_radius hb (hd i)
  second i := hasDerivAt_speed hb (hd i)
  first_le i := abs_speed_le hb (hd i)
  second_le i := abs_accel_le hb (hd i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
