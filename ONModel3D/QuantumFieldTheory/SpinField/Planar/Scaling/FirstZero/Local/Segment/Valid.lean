module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Strict.Defect

/-! The two windows stay nonnegative and compactly supported along
a nonnegative perturbation of the source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

variable {A B : Source} {t : ℝ}

theorem Valid.add (ha : Valid A) (hb : Valid B) : Valid (A + B) :=
  fun i => window_add (ha i) (hb i)

theorem Valid.smul (hb : Valid B) (ht : 0 ≤ t) : Valid (t • B) :=
  fun i => ⟨(hb i).1.smul_left (f := fun _ => t), fun x => mul_nonneg ht ((hb i).2 x)⟩

theorem Valid.segment (ha : Valid A) (hb : Valid B) (ht : 0 ≤ t) : Valid (A + t • B) :=
  ha.add (hb.smul ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
