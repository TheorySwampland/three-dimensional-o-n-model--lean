module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Functional
import Mathlib.MeasureTheory.Group.Integral

/-! Move the signed coefficient integral from the common origin back to the physical center of its hull. The address is rounded after the single shared translation. -/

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


local notation "a" => Subtype.val (Signal.step F j)

theorem translate (v : Flow.Family) (n : ℕ) (f : Point 2 → ℝ) :
    (∫ z in region F N (Book.sphere F.ratio g n), f z) =
      ∫ z in Flow.Joint.Density.Annulus.remote F N (v,g) n, f (z-g.1) := by
  have hm := measurable_region F N (Book.sphere F.ratio g n)
  have hs : Measurable (fun z : Point 2 => z-g.1) := measurable_id.sub measurable_const
  rw [remote,← integral_indicator hm,← integral_indicator (hm.preimage hs),
    ← integral_sub_right_eq_self _ g.1]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [Set.indicator,Set.mem_preimage]

def signed (Y : Space Direction) (k : ℕ) (z : Point 2) : ℝ :=
  (a^3)⁻¹ * coeff k (site F mark U V s j x y g (address a g.1 z) Y)

theorem integrable_signed (v : Flow.Family) (n : ℕ) (Y : Space Direction) (k : ℕ) :
    IntegrableOn (signed F mark U V s j x y g Y k)
      (Flow.Joint.Density.Annulus.remote F N (v,g) n) :=
  integrable_remote F N g (Signal.step F j) v n
    (fun c => (a^3)⁻¹ * coeff k (site F mark U V s j x y g c Y))

theorem measured (v : Flow.Family) (n : ℕ) (Y : Space Direction) (k : ℕ) :
    coeff k (sphere F N mark U V s j x y (Book.sphere F.ratio g n) Y) =
      ∫ z in Flow.Joint.Density.Annulus.remote F N (v,g) n,
        signed F mark U V s j x y g Y k z := by
  rw [interchange,translate F N g v n]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have he : address a 0 (z-g.1) = address a g.1 z := by
    simp only [Lag.Puncture.Tile.address,sub_zero]
  exact congrArg (fun c => (a^3)⁻¹ * coeff k (site F mark U V s j x y g c Y)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
