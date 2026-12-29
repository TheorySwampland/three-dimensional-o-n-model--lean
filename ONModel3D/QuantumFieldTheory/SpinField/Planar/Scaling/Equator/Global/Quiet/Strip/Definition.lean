module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Definition

/-! The closed active band and the two open buffers of a finite graph sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

def window (X : ℝ) : Set ℂ := {z | z.re ∈ Ioo 0 X ∧ |z.im| < 8*X}

def active (X : ℝ) (f g : ℝ → ℝ) : Set ℂ :=
  window X ∩ {z | z.im ∈ Icc (f z.re) (g z.re)}

def lower (X : ℝ) (f : ℝ → ℝ) : Set ℂ := window X ∩ {z | z.im < f z.re}

def upper (X : ℝ) (g : ℝ → ℝ) : Set ℂ := window X ∩ {z | g z.re < z.im}

structure Smooth (X : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  height : ∀ x ∈ Icc 0 X, |f x| ≤ X
  control : ∀ x ∈ Icc 0 X, ∃ m : ℝ, |m| ≤ 1/32 ∧
    ∀ y ∈ Icc 0 X, |f y - f x - m*(y-x)| ≤ 10000 / X * (y-x)^2

variable {X : ℝ} {f g : ℝ → ℝ}

theorem window_window (_hX : 0 < X) : Sweep.Window (window X) := by
  refine ⟨(measurableSet_Ioo.preimage Complex.continuous_re.measurable).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const).measurableSet, ?_⟩
  apply (Shoulder.window_box 0 X (8*X)).bounded.subset
  intro z hz
  simpa only [Shoulder.box, mem_ofPred_eq, Complex.zero_re, Complex.zero_im, sub_zero,
    abs_of_pos hz.1.1] using And.intro hz.1.2 hz.2

theorem window_active (hX : 0 < X) (hf : Measurable f) (hg : Measurable g) :
    Sweep.Window (active X f g) := by
  have hr := Complex.continuous_re.measurable
  have hi := Complex.continuous_im.measurable
  exact ⟨(window_window hX).measurable.inter ((measurableSet_le (hf.comp hr) hi).inter
    (measurableSet_le hi (hg.comp hr))), (window_window hX).bounded.subset inter_subset_left⟩

theorem window_lower (hX : 0 < X) (hf : Measurable f) : Sweep.Window (lower X f) :=
  ⟨(window_window hX).measurable.inter (measurableSet_lt Complex.continuous_im.measurable
    (hf.comp Complex.continuous_re.measurable)), (window_window hX).bounded.subset inter_subset_left⟩

theorem window_upper (hX : 0 < X) (hg : Measurable g) : Sweep.Window (upper X g) :=
  ⟨(window_window hX).measurable.inter (measurableSet_lt (hg.comp Complex.continuous_re.measurable)
    Complex.continuous_im.measurable), (window_window hX).bounded.subset inter_subset_left⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip
end
