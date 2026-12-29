module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Definition
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Resolve the axial fractional transformation into an offset and a dilation of a single skewed coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

variable {a b z x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Ioo (-a) b) (hz : a*z+b ≠ 0) (hs : 0 < 1 + skew a b z*x)

include ha hb

theorem unit_pos : 0 < unit a b := by unfold unit; positivity

theorem join_pos : 0 < join a b := by unfold join; positivity

include hx

omit ha hx in
theorem input_eq : 1 + (-1/b)*x = (b-x)/b := by
  field_simp
  ring

theorem past_eq : unit a b * (join a b + x/(1+(-1/b)*x)) = past a b x := by
  have he : 0 < b-x := sub_pos.mpr hx.2
  rw [input_eq hb]
  unfold unit join past
  field_simp
  ring

theorem past_pos : 0 < past a b x := by
  rw [past]
  rcases lt_or_ge 0 x with h | h
  · exact div_pos (add_pos ha h) (sub_pos.mpr hx.2)
  exact div_pos (by linarith only [hx.1]) (sub_pos.mpr (h.trans_lt hb))

include hz

omit ha hb hx in
theorem skew_eq : 1+skew a b z*x = (a*z+b+(z-1)*x)/(a*z+b) := by
  unfold skew
  rw [div_mul_eq_mul_div,add_div,div_self hz]

theorem split : 1 + z*past a b x =
    (a+b)/(b-x) * center a b z * (1+skew a b z*x) := by
  have he : 0 < b-x := sub_pos.mpr hx.2
  rw [skew_eq hz]
  unfold past center
  generalize hw : a*z+b = d at hz ⊢
  field_simp
  rw [← hw]
  ring

include hs

theorem position : (b*(z*past a b x)-a)/(1+z*past a b x) =
    offset a b z + (z/center a b z^2) * (x/(1+skew a b z*x)) := by
  have he : 0 < b-x := sub_pos.mpr hx.2
  have ht : a*z+b+(z-1)*x ≠ 0 := by
    rw [skew_eq hz] at hs
    exact fun h => hs.ne' (by rw [h,zero_div])
  rw [split ha hb hx hz,skew_eq hz]
  unfold past offset center
  generalize hv : a*z+b+(z-1)*x = e at ht ⊢
  generalize hw : a*z+b = d at hz ⊢
  field_simp
  rw [← hw,← hv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end
