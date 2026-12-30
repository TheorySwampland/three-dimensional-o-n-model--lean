module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! The weighted average of an increasing reading. Translating its
radius by d costs at most d times the height of the weight times the
range of the reading. No continuity of the reading is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average

open Filter MeasureTheory Set
open scoped Topology

variable {a b c d s t h B C K L ε α β : ℝ} {η F G U V P : ℝ → ℝ}

/-- A nonnegative test supported strictly inside the window. -/
structure Window (η : ℝ → ℝ) (a b K : ℝ) : Prop where
  interval : a < b
  continuous : Continuous η
  support : tsupport η ⊆ Ioo a b
  nonneg : 0 ≤ η
  positive : 0 < K
  bound : ∀ r, η r ≤ K

theorem window (hab : a < b) (hη : Continuous η) (hs : tsupport η ⊆ Ioo a b) (hn : 0 ≤ η) :
    ∃ K : ℝ, Window η a b K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image
    (hη.continuousOn : ContinuousOn η (Icc a b))
  refine ⟨max K 1,hab,hη,hs,hn,lt_max_of_lt_right one_pos,fun r => ?_⟩
  by_cases hr : r ∈ tsupport η
  · exact (hK ⟨r,Ioo_subset_Icc_self (hs hr),rfl⟩).trans (le_max_left ..)
  rw [image_eq_zero_of_notMem_tsupport hr]
  exact zero_le_one.trans (le_max_right ..)

theorem Window.compact (w : Window η a b K) : HasCompactSupport η :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) (w.support.trans Ioo_subset_Icc_self)

theorem integrable (hη : Continuous η) (hc : HasCompactSupport η) (hf : Monotone F) :
    Integrable (fun r => η r * F r) := by
  have ha : IntegrableOn F (tsupport η) := (hf.monotoneOn _).integrableOn_isCompact hc.isCompact
  refine (ha.continuousOn_mul hη.continuousOn hc.isCompact).integrable_of_forall_notMem_eq_zero
    fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]

theorem Window.integrable (w : Window η a b K) (hf : Monotone F) :
    Integrable (fun r => η r * F r) := Average.integrable w.continuous w.compact hf

def avg (η F : ℝ → ℝ) : ℝ := ∫ r, η r * F r

theorem Window.mono (w : Window η a b K) (hf : Monotone F) (hg : Monotone G)
    (h : ∀ r ∈ Ioo a b, F r ≤ G r) : avg η F ≤ avg η G := by
  refine integral_mono (w.integrable hf) (w.integrable hg) fun r => ?_
  by_cases hr : r ∈ tsupport η
  · exact mul_le_mul_of_nonneg_left (h r (w.support hr)) (w.nonneg r)
  simp only [image_eq_zero_of_notMem_tsupport hr,zero_mul,le_refl]

theorem mono_shift (hf : Monotone F) (d : ℝ) : Monotone (fun r => F (r+d)) :=
  fun _ _ h => hf (add_le_add h le_rfl)

private theorem interval_shift (a b : ℝ) (hf : Monotone F) (hn : ∀ r, 0 ≤ F r)
    (hb : ∀ r, F r ≤ B) (hd : 0 ≤ d) :
    (∫ r in a..b, F (r+d) - F r) ≤ d * B := by
  have hi (x y) : IntervalIntegrable F volume x y := hf.intervalIntegrable
  rw [intervalIntegral.integral_sub (mono_shift hf d).intervalIntegrable (hi _ _),
    intervalIntegral.integral_comp_add_right]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi a (a+d)) (hi _ (b+d))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi _ (b+d))
  have hl : 0 ≤ ∫ r in a..a+d, F r :=
    intervalIntegral.integral_nonneg_of_forall (le_add_of_nonneg_right hd) hn
  have hu : (∫ r in b..b+d, F r) ≤ ∫ _ in b..b+d, B :=
    intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd) (hi _ _)
      intervalIntegrable_const (fun r _ => hb r)
  rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at hu
  linarith only [h₁,h₂,hl,hu]

theorem Window.shift (w : Window η a b K) (hf : Monotone F)
    (hn : ∀ r, 0 ≤ F r) (hb : ∀ r, F r ≤ B) (hd : 0 ≤ d) :
    avg η (fun r => F (r+d)) - avg η F ≤ K * (d * B) := by
  have hi := (mono_shift hf d).intervalIntegrable (μ := volume) (a := a) (b := b)
  have hu := hi.sub hf.intervalIntegrable
  have he : avg η (fun r => F (r+d)) - avg η F =
      ∫ r in a..b, η r * (F (r+d)-F r) := by
    rw [avg,avg,← integral_sub (w.integrable (mono_shift hf d)) (w.integrable hf),
      intervalIntegral.integral_of_le w.interval.le]
    simp only [mul_sub]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport (fun h => hr (Ioo_subset_Ioc_self (w.support h))),
      zero_mul,zero_mul,sub_zero]
  rw [he]
  refine (intervalIntegral.integral_mono_on w.interval.le
    (hu.continuousOn_mul w.continuous.continuousOn) (hu.const_mul K) fun r _ =>
    mul_le_mul_of_nonneg_right (w.bound r) (sub_nonneg.mpr (hf (le_add_of_nonneg_right hd)))).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (interval_shift _ _ hf hn hb hd) w.positive.le

theorem Window.span (w : Window η a b K) (hf : Monotone F) (hn : ∀ r, 0 ≤ F r)
    (hb : ∀ r, F r ≤ B) (hs : s ≤ t) :
    avg η (fun r => F (r+t)) - avg η (fun r => F (r+s)) ≤ K * ((t-s) * B) := by
  have he := w.shift (mono_shift hf s) (fun _ => hn _) (fun _ => hb _) (sub_nonneg.mpr hs)
  simp only [add_assoc,sub_add_cancel] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average
