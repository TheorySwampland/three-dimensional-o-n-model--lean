module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.System
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The linear insertion at each sampled cell is the centered product on the ambient law for every supported combination of open words. The total signed mass remains in both terms. -/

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

open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

variable {S T : Finset Site} {c : Site}


variable {U s j} (hb : TreeJet.Baseline U s (-(j:ℤ)))
    (hc : TreeJet.Consistent U s (-(j:ℤ)))
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)

local notation "a₀" => Signal.step F j
local notation "H" => spin F mark U s j x g S
local notation "Q" => TreeJet.table hb S x
local notation "Y₀" => Relay.center Q (V s j x y ∘ crop hv)

include hc

set_option maxHeartbeats 1400000 in
theorem ambient (hw : support a₀ g.1 w ⊆ S) :
    site F mark U V s j x y g c (w.map (token Direction)).prod =
      (Q).law (Limb.place H (w.map (token Direction)).prod * Y₀) := by
  rw [site_word]
  change Density.hole U s j (V s j) x y c
    (letters mark a₀ g.1 w (support a₀ g.1 w)) * factors F mark U s j x w = _
  rw [Lag.Puncture.ambient_hole hb hc x hw hv,← TreeJet.Model.law_mul]
  refine congrArg (Q).law ?_
  funext z
  rw [Pi.mul_apply,Pi.mul_apply,point_product F mark U s j x g w hw (Subset.refl _) z]
  simp only [Function.comp_apply]
  exact mul_right_comm ..

set_option maxHeartbeats 1400000 in
theorem supported (Z : Space Direction)
    (hz : Graph.Measure.Supported (fun w => support a₀ g.1 w ⊆ S) Z) :
    site F mark U V s j x y g c Z = (Q).law (Limb.place H Z * Y₀) := by
  rw [mul_comm]
  let r := (Relay.pairing Q Y₀).comp (Limb.place H).toLinearMap
  change site F mark U V s j x y g c Z = r Z
  unfold Graph.Measure.Supported at hz
  induction hz using Submodule.span_induction with
  | mem W hW =>
    obtain ⟨⟨w,hw⟩,rfl⟩ := hW
    have ht : support a₀ g.1 w ⊆ S := hw.elim id fun e => by simp [support,e]
    rw [ambient F mark V x y g w hb hc hv ht,mul_comm]
    rfl
  | zero => rw [map_zero,map_zero]
  | add X Y _ _ hX hY => rw [map_add,map_add,hX,hY]
  | smul r X _ hX => rw [map_smul,map_smul,hX]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
