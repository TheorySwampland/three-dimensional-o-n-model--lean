module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Read
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unnormalized covariance already cancels the empty word. This identity uses the same probe in both terms and requires no assumption on the mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input

open Critical Network Network.Flow Finset MeasureTheory PowerSeries
open WordJet (Direction testNorm)
open Flow.Mark (Space Book Leg token)
open Lag.Puncture.Tile (address)
open QFTInfra.Foundation (Point)
open Lag.Endcap
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Frame κ) (N : Tuning κ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (s j : ℕ) (x y : X) (g : Sphere) (w : Multiset Leg)


theorem neutral (c : Site) : product F mark U V s j x y g 0 c = 0 := by
  simp only [product,Density.hole,Actual.Ancestor.Insert.pair,Density.probe,Function.comp_apply,
    letters,Multiset.map_zero,Multiset.prod_zero,map_one,mul_one,sub_self]

theorem empty : sphere F N mark U V s j x y g 1 = 0 := by
  have he := evaluated F N mark U V s j x y g 0
  rw [Multiset.map_zero,Multiset.prod_zero] at he
  ext k
  rw [he,coefficient]
  simp only [neutral,map_zero,mul_zero,integral_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
