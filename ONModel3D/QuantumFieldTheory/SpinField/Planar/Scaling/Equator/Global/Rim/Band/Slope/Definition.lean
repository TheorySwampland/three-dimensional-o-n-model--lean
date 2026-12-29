module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Window
import Mathlib.Tactic.Linarith

/-! The wall increment with its small corner removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

/-- The part of the new wall outside the small square at the origin. -/
def loose (r d q t H : ℝ) : Set ℂ :=
  Move.extra r d t H ∩ {z : ℂ | q^2*r ≤ |z.re| ∨ q^2*r ≤ |z.im|}

theorem window_extra (r d t H : ℝ) : Sweep.Window (Move.extra r d t H) := by
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isClosed_le Complex.continuous_re continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
    (isOpen_lt Complex.continuous_im
      (continuous_const.mul Complex.continuous_re)).measurableSet)), ?_⟩
  let a := 4*r - (1-d)*r
  refine isBounded_iff_forall_norm_le.mpr ⟨a + max H (|t| * a),?_⟩
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  have hx : |z.re| ≤ a := by rw [abs_of_nonpos h₂]; unfold a; linarith only [h₁]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hx (abs_le.mpr ⟨?_,?_⟩))
  · exact (neg_le_neg (le_max_left ..)).trans h₃.le
  refine h₄.le.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hx (abs_nonneg t)).trans (le_max_right ..)

theorem window_loose (r d q t H : ℝ) : Sweep.Window (loose r d q t H) :=
  ⟨(window_extra ..).measurable.inter
    ((isClosed_le continuous_const Complex.continuous_re.abs).measurableSet.union
      (isClosed_le continuous_const Complex.continuous_im.abs).measurableSet),
    (window_extra ..).bounded.subset inter_subset_left⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band
end
