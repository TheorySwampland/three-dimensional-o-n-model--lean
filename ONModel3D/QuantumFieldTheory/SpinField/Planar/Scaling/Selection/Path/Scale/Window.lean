module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Domains of the successive integral approximations on a scale of
Banach spaces. Negative weights provide a reserve for solving the equation
simultaneously at all positive weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale

open Filter Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → E} {a b r s t y : ℝ}

def amount (u : ℝ → E) (t : ℝ) : ℝ := ∫ z in (0 : ℝ)..t, ‖u z‖

def gap (u : ℝ → E) (a r t : ℝ) : ℝ := a * (1 + r) - amount u t

def middle (u : ℝ → E) (a r t : ℝ) : ℝ := r - gap u a r t / (2 * a)

structure Window (u : ℝ → E) (a r t : ℝ) : Prop where
  positive : 0 < a
  weight : r ∈ Ioc (-1 : ℝ) 1
  time : t ∈ Icc (0 : ℝ) 1
  room : 0 < gap u a r t

theorem prefix_subset (ht : t ∈ Icc (0 : ℝ) 1) : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc le_rfl ht.2

omit [NormedSpace ℝ E] in
theorem amount_nonneg (u : ℝ → E) (ht : 0 ≤ t) : 0 ≤ amount u t :=
  intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _

theorem amount_mono (hv : Travel v u) (hy : y ∈ Icc 0 t) (ht : t ∈ Icc (0 : ℝ) 1) :
    amount u y ≤ amount u t :=
  intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
    (Eventually.of_forall fun z => norm_nonneg (u z))
    (hv.integrable.norm.mono_set (prefix_subset ht))

theorem amount_ac (hv : Travel v u) : AbsolutelyContinuousOnInterval (amount u) 0 1 :=
  hv.integrable.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

namespace Window

omit [NormedSpace ℝ E] in
theorem full (hr : r ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hs : Travel.length u < a) (hm : amount u t ≤ Travel.length u) :
    Window u a r t := by
  refine ⟨ha, ⟨neg_one_lt_zero.trans hr.1, hr.2⟩, ht, sub_pos.mpr ?_⟩
  exact (hm.trans_lt hs).trans_le (le_mul_of_one_le_right ha.le (le_add_of_nonneg_right hr.1.le))

theorem earlier (h : Window u a r t) (hv : Travel v u) (hy : y ∈ Icc 0 t) :
    Window u a r y :=
  ⟨h.positive, h.weight, ⟨hy.1, hy.2.trans h.time.2⟩,
    h.room.trans_le (sub_le_sub_left (amount_mono hv hy h.time) _)⟩

omit [NormedSpace ℝ E]

theorem base (h : Window u a r t) : 0 < 1 + r := neg_lt_iff_pos_add'.mp h.weight.1

theorem extend (h : Window u a r t) (hab : a ≤ b) : Window u b r t :=
  ⟨h.positive.trans_le hab, h.weight, h.time,
    h.room.trans_le (sub_le_sub (mul_le_mul_of_nonneg_right hab h.base.le) le_rfl)⟩

theorem raise (h : Window u a s t) (hs : s ≤ r) (hr : r ≤ 1) : Window u a r t :=
  ⟨h.positive, ⟨h.weight.1.trans_le hs, hr⟩, h.time, h.room.trans_le
    (sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add_right hs _) h.positive.le) le_rfl)⟩

theorem middle_lt (h : Window u a r t) : middle u a r t < r :=
  sub_lt_self _ (div_pos h.room (mul_pos (by norm_num) h.positive))

theorem middle_gap (h : Window u a r t) :
    gap u a (middle u a r t) t = gap u a r t / 2 := by
  have ha := h.positive
  unfold middle gap
  field_simp
  ring

theorem middle_mem (h : Window u a r t) : Window u a (middle u a r t) t := by
  have hpos : 0 < gap u a (middle u a r t) t := by rw [h.middle_gap]; exact half_pos h.room
  refine ⟨h.positive, ⟨?_, h.middle_lt.le.trans h.weight.2⟩, h.time, hpos⟩
  have hp := (amount_nonneg u h.time.1).trans_lt (sub_pos.mp hpos)
  exact neg_lt_iff_pos_add'.mpr (pos_of_mul_pos_right hp h.positive.le)

end Window
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale
end
