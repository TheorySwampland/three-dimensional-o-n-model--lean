module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Letters
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the actual centered lattice insertion coefficient by coefficient, then extend linearly to the free commutative algebra of the old magnetic letters. -/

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


def value : Direction :=
  let a := Signal.step F j
  PowerSeries.mk fun k => ∫ z in region F N g,
    (a.val^3)⁻¹ * coeff k (product F mark U V s j x y g w (address a.val 0 z))

def sphere : Space Direction →ₗ[Direction] Direction :=
  Cut.Free.functional (value F N mark U V s j x y g)

theorem evaluated :
    sphere F N mark U V s j x y g (w.map (token Direction)).prod =
      value F N mark U V s j x y g w := by
  simpa only [sphere,Flow.Mark.token,Function.comp_id,Multiset.map_id] using
    Cut.Free.functional_product (value F N mark U V s j x y g) id w

theorem coefficient (k : ℕ) :
    coeff k (value F N mark U V s j x y g w) =
      ∫ z in region F N g, ((Signal.step F j).val^3)⁻¹ *
        coeff k (product F mark U V s j x y g w (address (Signal.step F j).val 0 z)) := by
  rw [value,coeff_mk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
