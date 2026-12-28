module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Scale

/-! Dilation and translation of a row act on all its windows.
The row is unchanged after a dilation and its inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row

open MeasureTheory Critical QFTInfra.Foundation QFTInfra.CFT
open Stress.Multiple.Expansion.Window
  (placeTest kelvin placeTest_support placeTest_comp placeTest_compact width)
open Stress.Geometry (radius_smul interaction_radius)
open Stress (ConformalLaw)
variable {X : Row} {r s : Spacing} {μ : FieldLaw 2} {Δ : ℝ}

def shrink (X : Row) (Δ : ℝ) (s : Spacing) := X.move Δ s 0

theorem compact.move (h : X.compact) (Δ : ℝ) (s : Spacing) (p : Point 2) :
    (X.move Δ s p).compact := fun i => placeTest_compact Δ s p (h i)

theorem good.shrink (h : X.good) (Δ : ℝ) (s : Spacing) :
    (X.shrink Δ s).good := fun i => scale_good Δ s (h i)

theorem inside.shrink (h : X.inside) (Δ : ℝ) (hs : s.val ≤ 1) :
    (X.shrink Δ s).inside := by
  intro i
  refine ⟨h.good.shrink Δ s i,?_⟩
  intro p hp
  obtain ⟨y,hy,rfl⟩ := scale_support Δ s (h i).1.1 hp
  rw [interaction_radius,radius_smul s.property.le]
  exact (mul_le_of_le_one_left (show 0 ≤ radius y from Real.sqrt_nonneg _) hs).trans_lt
    ((interaction_radius _).symm.trans_lt ((h i).2 y hy))

theorem move_move (X : Row) (Δ : ℝ) (s r : Spacing) (x y : Point 2) :
    (X.move Δ r x).move Δ s y = X.move Δ (width s r) (s.val • x + y) := by
  have he : placeTest Δ s y ∘ placeTest Δ r x =
      ⇑(placeTest Δ (width s r) (s.val • x + y)) := funext (placeTest_comp Δ s r x y)
  simp only [move,map,← Function.comp_assoc,he]

theorem shrink_shrink (X : Row) (Δ : ℝ) (r s : Spacing) :
    (X.shrink Δ r).shrink Δ s = X.shrink Δ (width s r) := by
  rw [shrink,shrink,move_move,smul_zero,add_zero]
  rfl

theorem shrink_unit (X : Row) (Δ : ℝ) : X.shrink Δ unit = X := by
  have he : placeTest Δ unit 0 ∘ X.test = X.test := funext fun _ => place_unit ..
  simp only [shrink,move,map,he]

theorem shrink_invert (hx : X.good) (Δ : ℝ) (r : Spacing) :
    (X.shrink Δ r).invert Δ = (X.invert Δ).shrink Δ (rev r) := by
  have he : kelvin Δ ∘ (placeTest Δ r 0 ∘ X.test) =
      placeTest Δ (rev r) 0 ∘ (kelvin Δ ∘ X.test) := funext fun i => kelvin_scale Δ r (hx i)
  simp only [shrink,move,invert,map,he]

theorem shrink_pair (hc : ConformalLaw μ Δ) (hx : X.compact)
    (s : Spacing) : pair μ (X.shrink Δ s) (X.shrink Δ s) = pair μ X X :=
  (pair_move hc hx hx s 0).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row
end
