module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Bound.Kernel

/-! The left and right resets and their combined pair weight retain
joint measurability and the unit bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open MeasureTheory

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]

private def swapSlots (z : C × A × B) : C × B × A := (z.1, z.2.swap)

private theorem measurable_swapSlots : Measurable (swapSlots (C := C) (A := A) (B := B)) :=
  measurable_fst.prodMk (measurable_swap.comp measurable_snd)

namespace Table

variable (D : Table C A B)

private theorem norm_r (c : C) (a : A) : ‖(D.r c a : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D.r_pos c a)]
  exact D.r_le c a

private theorem norm_s (c : C) (b : B) : ‖(D.s c b : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D.s_pos c b)]
  exact D.s_le c b

theorem left_measurable {f : C × A × B → ℂ} (hf : Measurable f) : Measurable (D.left f) :=
  kernel_left_measurable D.μ D.r D.measurable_r hf

theorem right_measurable {f : C × A × B → ℂ} (hf : Measurable f) : Measurable (D.right f) :=
  (kernel_left_measurable D.ν D.s D.measurable_s
    (hf.comp measurable_swapSlots)).comp measurable_swapSlots

theorem left_le {f : C × A × B → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : C × A × B) :
    ‖D.left f z‖ ≤ 1 :=
  kernel_left_le D.μ D.r (norm_r D) hf z

theorem right_le {f : C × A × B → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : C × A × B) :
    ‖D.right f z‖ ≤ 1 :=
  kernel_left_le D.ν D.s (norm_s D) (f := f ∘ swapSlots) (fun w => hf (swapSlots w)) (swapSlots z)

theorem weight_measurable : Measurable D.weight := by
  have hr {g : Pair C A B → A} (hg : Measurable g) :
      Measurable (fun z => (D.r z.1 (g z) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (D.measurable_r.comp (measurable_fst.prodMk hg))
  have hs {g : Pair C A B → B} (hg : Measurable g) :
      Measurable (fun z => (D.s z.1 (g z) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (D.measurable_s.comp (measurable_fst.prodMk hg))
  have hl : Measurable (fun z : Pair C A B => z.2.1) := measurable_fst.comp measurable_snd
  have hq : Measurable (fun z : Pair C A B => z.2.2) := measurable_snd.comp measurable_snd
  exact (((hr (measurable_fst.comp hl)).mul (hr (measurable_fst.comp hq))).mul
    (hs (measurable_snd.comp hl))).mul (hs (measurable_snd.comp hq))

theorem weight_le (z : Pair C A B) : ‖D.weight z‖ ≤ 1 := by
  have hm {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  exact hm (hm (hm (norm_r D _ _) (norm_r D _ _)) (norm_s D _ _)) (norm_s D _ _)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
