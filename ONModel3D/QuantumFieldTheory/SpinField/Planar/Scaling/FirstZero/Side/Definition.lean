module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Price

/-! A single pair of coincident positive insertions. The two fixed
negative tests may overlap and may meet the limiting point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision Filter QFTInfra.Foundation
open scoped Topology

def SquareZero (μ : FieldLaw 2) : Prop :=
  ∀ x : Point 2, ∀ f : ℕ → RealTest, Concentrates f x →
    ∀ g : RealTest, Window g → Tendsto (fun n => moment μ [f n,f n] [g,g]) atTop (𝓝 0)

namespace Side

def Vanish (μ : FieldLaw 2) (f : ℕ → RealTest) (u v : RealTest) : Prop :=
  Tendsto (fun n => (moment μ [f n,f n] [u,v]).re) atTop (𝓝 0)

def Above (x : Point 2) (i : Fin 3) (u : RealTest) : Prop :=
  Window u ∧ ∃ t : ℝ, x i < t ∧ ∀ y, u y ≠ 0 → t < y i

def Below (x : Point 2) (i : Fin 3) (u : RealTest) : Prop :=
  Window u ∧ ∃ t : ℝ, t < x i ∧ ∀ y, u y ≠ 0 → y i < t

end Side
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
end
