module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Template
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read every source coefficient as the sum of its real shell integrals. The inner template uses the shell after the cut. The original and empty diagrams use the current one. -/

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


omit [Fintype κ] in
theorem full (v : Flow.Family) (Y : Space Direction) :
    coeff k (total F D g T Y) =
      ∑ n ∈ range T, ∫ z in Flow.Joint.Density.Annulus.remote F N (v,g) n, J Y k z := by
  simp only [total,LinearMap.sum_apply,map_sum]
  exact sum_congr rfl fun n _ => measured F N mark U V s j x y g v n Y k

variable {F b g}
    (he : F.ends = b.ends) (hf : Fit F) (ha : Flow.Slot.Placement F (1/3))
    (hg : ∃ a : ℤ, g.2.val = F.period^a)

include hf hg in
theorem bare (v : Flow.Family) :
    coeff k (Measured.bare F b L G D g T) =
      ∑ n ∈ range T, ∫ z in Flow.Joint.Density.Annulus.remote F N (v,g) n,
        J (Z (Frame.shellsOnly ((v,g),n))) k z := by
  rw [Measured.bare,map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [shells b L G D hf hg v]
  exact measured F N mark U V s j x y g v n _ k

include he hf ha hg in
theorem tail (v : Flow.Family) (i : κ) :
    coeff k (Measured.tail F b L G D g T i) =
      ∑ n ∈ range T, ∑ d, F.ends.right i d *
        ∫ z in Flow.Joint.Density.Annulus.remote F N (v,g) (n+1),
          J (Z (F.core' d (g,n))) k z := by
  rw [tail_read b L G D hf ha he hg]
  simp only [map_sum,coeff_smul,smul_eq_mul]
  refine sum_congr rfl fun n _ => sum_congr rfl fun d _ => ?_
  rw [measured F N mark U V s j x y g v (n+1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
