module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Field.CorrelationFunction.Euclidean
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Euclidean Ward identities on separating spheres

Use the outward normal and the convention in which minus the stress flux
acts on the enclosed insertions. Radial projection of volume on a ball gives
its surface measure after multiplication by dimension divided by radius.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Theory.Symmetry

open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction MeasureTheory

/-- Components in an orthonormal Euclidean frame, with time at index zero. -/
abbrev TensorField (d : ℕ) (V : Type*) : Type _ := Fin (d + 1) → Fin (d + 1) → V

/-- An infinitesimal transformation of positions and the full variation of a
local insertion, including the transport of its position. -/
structure Variation (d : ℕ) (V : Type*) where
  /-- Velocity of the spacetime coordinates. -/
  velocity : Point d → Point d
  /-- Local field representing the infinitesimal change at this point. -/
  act : Point d → V → V

/-- The Ward identity in every separated correlator. The radius is positive
and the surface avoids all insertions. The integral uses Euclidean volume
on the coordinate space, not the metric from its product norm. -/
def HasWardIdentity {d : ℕ} {V : Type*} (G : SeparatedKernel d V ℂ)
    (T : TensorField d V) (g : Variation d V) : Prop :=
  ∀ (n : ℕ) (a : Fin n → V) (x : Config d n), Function.Injective x →
    ∀ (c : Point d) (r : ℝ), 0 < r → (∀ i, radius (x i - c) ≠ r) →
      let ball := {y : Point d | radius y < r}
      let flux := fun y : Point d =>
        let N := (radius y)⁻¹ • y
        let u := c + r • N
        ∑ i, ∑ j, ((N i * g.velocity u j : ℝ) : ℂ) *
          G (n + 1) (Fin.cons (T i j) a) (Fin.cons u x)
      IntegrableOn flux ball volume ∧
        -(((d + 1 : ℝ) / r : ℝ) : ℂ) * (∫ y in ball, flux y) =
          ∑ i, if radius (x i - c) < r then G n (Function.update a i (g.act (x i) (a i))) x else 0

end QFTInfra.Theory.Symmetry
end
