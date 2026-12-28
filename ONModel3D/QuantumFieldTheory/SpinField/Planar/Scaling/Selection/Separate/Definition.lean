module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition

/-! Real magnetic observables used to distinguish probe-normalized limits.
Only compact tests with pairwise disjoint closed supports are observed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate

open Critical Filter FirstZero.Ball
open scoped Topology

structure Test where
  n : ℕ
  l : Fin n → Fin 2
  f : Fin n → RealTest
  compact : ∀ i, HasCompactSupport ⇑(f i)
  separate : FirstZero.Ball.Separate f

def read (i : Test) (μ : FieldLaw 2) : ℝ := RealWord μ i.l i.f

theorem sync {α : Type} {L : Filter α} {ρ : α → FieldLaw 2} {μ : FieldLaw 2}
    (hl : HasFieldLimit L ρ μ) (i : Test) :
    Tendsto (fun j => read i (ρ j)) L (𝓝 (read i μ)) :=
  (hl.2 i.n (fun k => componentTest (i.l k) (i.f k))).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate
end
