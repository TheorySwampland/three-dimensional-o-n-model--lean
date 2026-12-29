module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Definition
import Mathlib.Tactic.Linarith

/-! Bounded measurable pieces in the side and bottom motions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

theorem window_wall (W t H : ℝ) : Sweep.Window (wall W t H) := by
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
    (isOpen_lt Complex.continuous_im
      (continuous_const.mul Complex.continuous_re)).measurableSet)), ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨W + max H (|t| * W), ?_⟩
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (by rw [abs_of_pos h₁]; exact h₂.le) (abs_le.mpr ⟨?_,?_⟩))
  · exact (neg_le_neg (le_max_left ..)).trans h₃.le
  · exact h₄.le.trans ((mul_le_mul (le_abs_self _) h₂.le h₁.le (abs_nonneg _)).trans
      (le_max_right ..))

theorem window_panel (W H x : ℝ) : Sweep.Window (panel W H x) :=
  (window_wall ..).union
    ⟨(window_wall ..).measurable.inter
      (isClosed_le continuous_const Complex.continuous_re).measurableSet,
      (window_wall ..).bounded.subset inter_subset_left⟩

theorem window_far (r q : ℝ) : Sweep.Window (far r q) := by
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
    ((isOpen_lt Complex.continuous_im continuous_const).measurableSet.inter
    ((isClosed_le continuous_const Complex.continuous_re.abs).measurableSet.union
      (isClosed_le continuous_const Complex.continuous_im.abs).measurableSet)))), ?_⟩
  refine (Flat.window_room (4*r) (2*r)).bounded.subset ?_
  rintro z ⟨a,b,c,d,-⟩
  exact ⟨by rw [abs_of_neg b]; linarith only [a],abs_lt.mpr ⟨by linarith only [c],d⟩⟩

theorem window_bed (r t H : ℝ) : Sweep.Window (bed r t H) := by
  refine ⟨(isOpen_lt Complex.continuous_re.abs continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
    (isOpen_lt Complex.continuous_im (continuous_const.add
      (continuous_const.mul Complex.continuous_re))).measurableSet), ?_⟩
  refine (Flat.window_room (4*r) (H + |t| * (4*r))).bounded.subset ?_
  rintro z ⟨hx,hy,h⟩
  refine ⟨hx,?_⟩
  rw [abs_of_pos hy]
  refine h.trans_le (add_le_add le_rfl ((le_abs_self _).trans ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg t)

theorem window_deep (r : ℝ) : Sweep.Window (deep r) := by
  refine ⟨(isOpen_lt Complex.continuous_re.abs continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
    (isOpen_lt Complex.continuous_im continuous_const).measurableSet), ?_⟩
  refine (Flat.window_room (4*r) (5*r)).bounded.subset ?_
  rintro z ⟨hx,hy,h⟩
  exact ⟨hx,by rw [abs_of_neg h]; linarith only [hy]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
