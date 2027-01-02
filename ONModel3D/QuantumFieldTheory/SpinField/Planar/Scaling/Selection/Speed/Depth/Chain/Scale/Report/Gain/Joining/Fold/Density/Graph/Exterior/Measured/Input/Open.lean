module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Source
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Express the true marked source on the same translated cells as its empty subtraction. The target scalar is inserted in the free word space before coefficient extraction. -/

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


open Reconcile.Dynamic (state)
variable [Fintype κ] (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (G : Sphere → Matrix κ κ Direction)
    {v : Flow.Family} (T k : ℕ)

local notation "D" => sphere F N mark U V s j x y
local notation "Z" => state b L G F
local notation "J" => signed F mark U V s j x y g


variable {F g}

def opened (F : Frame κ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (G : Sphere → Matrix κ κ Direction) (v : Flow.Family) (g : Sphere)
    (a : Direction) (n : ℕ) : Space Direction :=
  state b L G F (Frame.wrap ((v,g),n)) - a • state b L G F (Frame.shellsOnly ((v,g),n))

theorem field (hf : Fit F) (e : Room.Enclosure F v g) (a : Direction) (n : ℕ) :
    masked F b L G D g (Z v) n - a * masked F b L G D g 1 n =
      D (Book.sphere F.ratio g n) (opened F b L G v g a n) := by
  rw [wrapped b L G D hf e,shells b L G D hf e.power v,opened,
    map_sub,map_smul,smul_eq_mul]

theorem marked (hf : Fit F) (e : Room.Enclosure F v g) (a : Direction) :
    coeff k (∑ n ∈ range T, (masked F b L G D g (Z v) n - a * masked F b L G D g 1 n)) =
      ∑ n ∈ range T, ∫ z in Flow.Joint.Density.Annulus.remote F N (v,g) n,
        J (opened F b L G v g a n) k z := by
  rw [map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [field N mark U V s j x y b L G hf e]
  exact measured F N mark U V s j x y g v n _ k

theorem signed_open (a : Direction) (n : ℕ) (z : Point 2) :
    J (opened F b L G v g a n) k z =
      let c := address (Signal.step F j).val g.1 z
      let Y := site F mark U V s j x y g c
      ((Signal.step F j).val^3)⁻¹ * coeff k
        (Y (Z (Frame.wrap ((v,g),n))) - a * Y (Z (Frame.shellsOnly ((v,g),n)))) := by
  rw [signed,opened,map_sub,map_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
