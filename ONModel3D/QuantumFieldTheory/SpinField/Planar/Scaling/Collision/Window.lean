module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup

/-! Compact magnetic windows and the two equal positive and negative
labels used in the double-collision test. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter QFTInfra.Foundation
open scoped Topology

def Window (f : RealTest) : Prop := HasCompactSupport ⇑f ∧ ∀ x, 0 ≤ f x

def Windows (f : List RealTest) : Prop := ∀ u ∈ f, Window u

theorem Concentrates.window {f : ℕ → RealTest} {x : Point 2} (hf : Concentrates f x) (j : ℕ) :
    Window (f j) := ⟨(hf.1 j).1, (hf.1 j).2.1⟩

/-- Two positive legs use a common window and so do the two negative
legs. Their widths can vary independently. -/
def DoubleCollision (μ : FieldLaw 2) : Prop :=
  ∀ x y : Point 2, x ≠ y → ∀ f g : ℕ → RealTest, Concentrates f x → Concentrates g y →
    Tendsto (fun j => moment μ [f j, f j] [g j, g j]) atTop (𝓝 0)

theorem double_of_vanishing {μ : FieldLaw 2} (h : VanishingCollisions μ) :
    DoubleCollision μ := by
  intro x y hxy f g hf hg
  have ht := h 2 le_rfl x y hxy (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)
  simpa only [moment, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Fin.prod_const, sq] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
