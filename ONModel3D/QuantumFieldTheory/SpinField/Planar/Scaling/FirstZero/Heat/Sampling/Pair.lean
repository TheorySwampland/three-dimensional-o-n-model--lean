module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Definition

/-! A two-point reading uses the second mixed moment along the
given field limit. No convergence at other spacings is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Collision Filter
open scoped Topology

theorem tendsto_pair {ι : Type} {L : Filter ι} {X : ι → FieldLaw 2} {μ : FieldLaw 2}
    (hl : HasFieldLimit L X μ) (f g : RealTest) :
    Tendsto (fun i => pair (X i) f g) L (𝓝 (pair μ f g)) := by
  simpa only [pair, windowPair, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] using (hl.2 2 ![componentTest 0 f, componentTest 0 g]).2.2.const_mul 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
