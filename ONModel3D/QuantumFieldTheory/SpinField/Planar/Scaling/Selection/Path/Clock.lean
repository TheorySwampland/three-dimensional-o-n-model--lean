module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An absolutely continuous change of path parameter. Adding a strictly
positive constant to the speed retains an inverse even on intervals where
the control stops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set MeasureTheory
open scoped Topology

structure Clock (q : ℝ → ℝ) (a : ℝ) : Prop where
  positive : 0 < a
  nonneg : ∀ t, 0 ≤ q t
  integrable : IntervalIntegrable q volume 0 1
  short : a * (∫ t in (0 : ℝ)..1, q t) < 1

namespace Clock

def slack (q : ℝ → ℝ) (a : ℝ) : ℝ := 1 - a * (∫ t in (0 : ℝ)..1, q t)

def time (q : ℝ → ℝ) (a t : ℝ) : ℝ :=
  slack q a * t + a * (∫ u in (0 : ℝ)..t, q u)

variable {q : ℝ → ℝ} {a : ℝ}

theorem start : time q a 0 = 0 := by simp [time]

theorem finish : time q a 1 = 1 := by rw [time, slack, mul_one, sub_add_cancel]

theorem slack_pos (h : Clock q a) : 0 < slack q a := sub_pos.mpr h.short

theorem ac (h : Clock q a) : AbsolutelyContinuousOnInterval (time q a) 0 1 := by
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 1 :=
    LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
      (lipschitzOnWith_iff_dist_le_mul.mpr fun x _ y _ => by simp)
  exact (hid.const_mul (slack q a)).add
    ((h.integrable.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).const_mul a)

theorem derivative (h : Clock q a) :
    ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (time q a) (slack q a + a * q t) t := by
  filter_upwards [h.integrable.ae_hasDerivAt_integral] with t ht ht'
  rw [uIcc_of_le zero_le_one] at ht
  have hi := ht ht' 0 (left_mem_Icc.mpr zero_le_one)
  simpa only [mul_one] using!
    (((hasDerivAt_id' t).const_mul (slack q a)).add (hi.const_mul a))

theorem lower (h : Clock q a) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    slack q a * (t - s) ≤ time q a t - time q a s := by
  have hq : IntervalIntegrable q volume 0 t := h.integrable.mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl ht.2)
  have hmon := intervalIntegral.integral_mono_interval le_rfl hs.1 hst
    (Eventually.of_forall fun t => h.nonneg t) hq
  unfold time
  linarith only [mul_le_mul_of_nonneg_left hmon h.positive.le]

theorem strictMono (h : Clock q a) : StrictMonoOn (time q a) (Icc 0 1) := by
  intro s hs t ht hst
  exact sub_pos.mp ((mul_pos h.slack_pos (sub_pos.mpr hst)).trans_le (h.lower hs ht hst.le))

theorem maps (h : Clock q a) : MapsTo (time q a) (Icc 0 1) (Icc 0 1) := by
  intro t ht
  exact ⟨start.symm.le.trans (h.strictMono.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1),
    (h.strictMono.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2).trans finish.le⟩

/-- Extend the inverse of the time change by constants outside the unit interval. -/
theorem inverse (h : Clock q a) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, time q a (ψ t) = t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ψ (time q a t) = t := by
  let p (t : ℝ) := min 1 (max 0 t)
  have hc : Continuous p := continuous_const.min (continuous_const.max continuous_id)
  have hp (t : ℝ) : p t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hc' := h.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at hc'
  have hu := intermediate_value_Icc zero_le_one hc'
  rw [start, finish] at hu
  have hex (t : ℝ) : ∃ s ∈ Icc (0 : ℝ) 1, time q a s = p t := hu (hp t)
  choose ψ hψ he using hex
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : time q a (ψ t) = t :=
    (he t).trans (by rw [show p t = min 1 (max 0 t) from rfl,
      max_eq_right ht.1, min_eq_right ht.2])
  refine ⟨ψ, ?_, hψ, hr, fun t ht => h.strictMono.injOn (hψ _) ht (hr _ (h.maps ht))⟩
  have hl (s t : ℝ) : slack q a * (ψ s - ψ t) ≤ |p s - p t| := by
    rcases le_total (ψ t) (ψ s) with hle | hle
    · refine le_trans ?_ (le_abs_self _)
      simpa only [he] using h.lower (hψ t) (hψ s) hle
    exact (mul_nonpos_of_nonneg_of_nonpos h.slack_pos.le
      (sub_nonpos.mpr hle)).trans (abs_nonneg _)
  apply continuous_iff_continuousAt.mpr
  intro t
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := t))
    (slack q a * ε) (mul_pos h.slack_pos hε)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hnear := hdist hs
  rw [Real.dist_eq] at hnear
  rw [Real.dist_eq, abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ h.slack_pos.le
    rw [abs_sub_comm] at hnear
    linarith only [hl t s, hnear]
  · exact lt_of_mul_lt_mul_left ((hl s t).trans_lt hnear) h.slack_pos.le

end Clock
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end
