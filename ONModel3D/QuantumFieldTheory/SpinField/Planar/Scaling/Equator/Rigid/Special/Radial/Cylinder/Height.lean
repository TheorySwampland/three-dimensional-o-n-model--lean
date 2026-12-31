module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A symmetric vertical shutter with unit flux through each end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

def depth (s : ℝ) (n : ℕ) : ℝ := (3/4:ℝ)^n * (s/50)

def pulse (d t : ℝ) : ℝ := pulseAt (d/2) (t - 17*d/16)

def rise (d t : ℝ) : ℝ := ∫ u in Iic t, pulse d u

def height (d t : ℝ) : ℝ := 1 - rise d t - rise d (-t)

variable {s d t : ℝ}

theorem depth_pos (hs : 0 < s) (n : ℕ) : 0 < depth s n := by
  unfold depth
  positivity

theorem depth_le (hs : 0 < s) (n : ℕ) : depth s n ≤ s/50 :=
  mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))

theorem depth_limit (s : ℝ) : Tendsto (depth s) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (3/4:ℝ)^n * (s/50)) atTop (𝓝 0)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num : (3/4:ℝ) < 1)).mul_const (s/50)

theorem pulse_smooth (d : ℝ) : ContDiff ℝ ∞ (pulse d) :=
  (pulseAt_smooth _).comp (contDiff_id.sub contDiff_const)

theorem pulse_nonneg (hd : 0 < d) (t : ℝ) : 0 ≤ pulse d t :=
  mul_nonneg (inv_nonneg.mpr (half_pos hd).le) (Radial.pulse.nonneg_normed _)

theorem pulse_lo (hd : 0 < d) (ht : t ≤ d) : pulse d t = 0 :=
  pulseAt_zero (half_pos hd) (by linarith [neg_le_abs (t - 17*d/16)])

theorem pulse_hi (hd : 0 < d) (ht : 9*d/8 ≤ t) : pulse d t = 0 :=
  pulseAt_zero (half_pos hd) (by linarith [le_abs_self (t - 17*d/16)])

theorem pulse_bounds (hd : 0 < d) (ht : t ∈ tsupport (pulse d)) : d ≤ t ∧ t ≤ 9*d/8 := by
  refine (show tsupport (pulse d) ⊆ Icc d (9*d/8) from ?_) ht
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  exact ⟨le_of_not_gt fun h => hx (pulse_lo hd h.le),le_of_not_gt fun h => hx (pulse_hi hd h.le)⟩

theorem pulse_integrable (hd : 0 < d) : Integrable (pulse d) :=
  (pulse_smooth d).continuous.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) fun _ hx => pulse_bounds hd hx)

theorem pulse_mass (hd : 0 < d) : ∫ t, pulse d t = 1 := by
  unfold pulse
  rw [integral_sub_right_eq_self, pulseAt_mass (half_pos hd)]

theorem rise_deriv (hd : 0 < d) (t : ℝ) : HasDerivAt (rise d) (pulse d t) t := by
  have h := pulse_integrable hd
  have he : rise d = fun t => rise d 0 + ∫ u in (0:ℝ)..t, pulse d u := by
    funext t
    have := intervalIntegral.integral_Iic_sub_Iic h.integrableOn (h.integrableOn (s := Iic t))
      (a := (0:ℝ)) (b := t)
    rw [← this]
    simp only [rise,add_sub_cancel]
  rw [he]
  exact ((pulse_smooth d).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

theorem rise_smooth (hd : 0 < d) : ContDiff ℝ ∞ (rise d) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (rise_deriv hd t).differentiableAt,?_⟩
  rw [funext fun t => (rise_deriv hd t).deriv]
  exact pulse_smooth d

theorem rise_zero (hd : 0 < d) (ht : t ≤ d) : rise d t = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hu => pulse_lo hd (le_trans hu ht)

theorem rise_one (hd : 0 < d) (ht : 9*d/8 ≤ t) : rise d t = 1 := by
  refine Eq.trans ?_ (pulse_mass hd)
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hu =>
    pulse_hi hd (ht.trans (not_le.mp hu).le)

theorem height_smooth (hd : 0 < d) : ContDiff ℝ ∞ (height d) :=
  (contDiff_const.sub (rise_smooth hd)).sub ((rise_smooth hd).comp contDiff_neg)

theorem height_deriv (hd : 0 < d) (t : ℝ) :
    HasDerivAt (height d) (pulse d (-t) - pulse d t) t := by
  have h := ((rise_deriv hd t).const_sub 1).sub
    ((rise_deriv hd (-t)).comp t (hasDerivAt_id' t).neg)
  convert h using 1
  · rfl
  ring

theorem height_one (hd : 0 < d) (ht : |t| ≤ d) : height d t = 1 := by
  rw [height,rise_zero hd (le_trans (le_abs_self t) ht),rise_zero hd ((neg_le_abs t).trans ht)]
  simp

theorem height_zero (hd : 0 < d) (ht : 9*d/8 ≤ |t|) : height d t = 0 := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    rw [height,rise_one hd ht,rise_zero hd (by linarith)]
    ring
  · rw [abs_of_nonpos h] at ht
    rw [height,rise_one hd ht,rise_zero hd (h.trans hd.le)]
    ring

theorem height_bounds (hd : 0 < d) (t : ℝ) : 0 ≤ height d t ∧ height d t ≤ 1 := by
  have hb (x : ℝ) : 0 ≤ rise d x ∧ rise d x ≤ 1 := by
    refine ⟨integral_nonneg (pulse_nonneg hd),?_⟩
    exact (setIntegral_le_integral (pulse_integrable hd) (.of_forall (pulse_nonneg hd))).trans_eq
      (pulse_mass hd)
  unfold height
  rcases le_total t 0 with h | h
  · rw [rise_zero hd (h.trans hd.le)]
    constructor <;> linarith [(hb (-t)).1,(hb (-t)).2]
  · rw [rise_zero hd (t := -t) (by linarith)]
    constructor <;> linarith [(hb t).1,(hb t).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end
