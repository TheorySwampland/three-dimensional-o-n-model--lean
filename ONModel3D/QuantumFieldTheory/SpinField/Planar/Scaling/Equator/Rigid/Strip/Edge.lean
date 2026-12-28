module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The upper boundary, in the coordinate r = 1/(1+exp t). The
singular angle is r = c. Only one side of the midpoint is needed
for detection of a nonconstant posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set
open scoped Topology

variable {P : ℝ → ℝ} {c r : ℝ}

def top (c r : ℝ) := shift c (c - r)

def height (r : ℝ) := 2 * Real.sqrt (r * (1 - r))

def signal (P : ℝ → ℝ) (s c r : ℝ) := height r * (P s - P (s + top c r))

theorem top_split (c r : ℝ) :
    top c r = Real.log (1 - r) + Real.log r - 2 * Real.log (c - r) := by
  rw [top, shift, step, step, show c - r + (1 - c) = 1 - r by ring,
    show c - r + -c = -r by ring, Real.log_neg_eq_log]
  ring

theorem top_log (hr : r ∈ Ioo (0 : ℝ) 1) (hne : c ≠ r) :
    top c r = Real.log ((1 - r) * r / (c - r) ^ 2) := by
  have h₁ := sub_pos.mpr hr.2
  rw [Real.log_div (mul_ne_zero h₁.ne' hr.1.ne') (pow_ne_zero _ (sub_ne_zero.mpr hne)),
    Real.log_mul h₁.ne' hr.1.ne', Real.log_pow, top_split]
  norm_num

theorem top_surjective (v : ℝ) : ∃ r ∈ Ioo ((1 : ℝ) / 2) 1, top (1 / 2) r = v := by
  obtain ⟨t, ht, he⟩ := frequency_surjective v
  have hx := Real.exp_pos t
  have hp := Real.exp_lt_one_iff.mpr ht
  let r := 1 / (1 + Real.exp t)
  have hr : 1 / 2 < r := by
    unfold r
    field_simp
    linarith
  have hs : r < 1 := (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ hx)
  refine ⟨r, ⟨hr, hs⟩, ?_⟩
  rw [top_log ⟨by positivity, hs⟩ hr.ne, ← he, frequency]
  congr 1
  have hq : 1 / 2 - r ≠ 0 := sub_ne_zero.mpr hr.ne
  have hz : 1 - Real.exp t ≠ 0 := sub_ne_zero.mpr hp.ne'
  apply (div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hz)).mpr
  unfold r
  field_simp
  ring

theorem continuous_height : Continuous height := by unfold height; fun_prop

theorem height_pos (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < height r :=
  mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hr.1 (sub_pos.mpr hr.2)))

theorem Band.signal_continuous (h : Band P) (s : ℝ) :
    ContinuousOn (signal P s (1 / 2)) (Ioo ((1 : ℝ) / 2) 1) := by
  intro r hr
  have h₁ : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans hr.1
  have h₂ := sub_pos.mpr hr.2
  have h₃ := sub_ne_zero.mpr hr.1.ne
  unfold signal
  simp only [top_split]
  have hh := continuous_height
  have hp := h.continuous
  fun_prop (disch := first | assumption | positivity)

theorem Band.signal_angle (h : Band P) (s : ℝ) (hne : c ≠ r) :
    ContinuousAt (fun a => signal P s a r) c := by
  have hp := h.continuous
  have hn := sub_ne_zero.mpr hne
  simp only [signal, top_split]
  fun_prop (disch := assumption)

theorem Band.measurable_signal (h : Band P) (s c : ℝ) : Measurable (signal P s c) := by
  have hp := h.continuous
  have hh := continuous_height
  unfold signal
  simp only [top_split]
  fun_prop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
