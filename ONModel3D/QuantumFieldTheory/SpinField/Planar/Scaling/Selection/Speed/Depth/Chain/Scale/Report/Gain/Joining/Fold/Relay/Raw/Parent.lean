module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Coarse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Read the unprojected parent output as the precise child term paired against the physical one-step law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw

open Critical Finset WordJet PowerSeries Reference Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Stress.Insertion.Radial (Word)
open Layout (point mark mesh height)
open Compare (fine coarse fineRead coarseRead fineSite coarseSite)
open TreeJet (Kernel Model report)
open Exchange.Lift (view)
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i D k l : ℕ} {p : Site} {R ρ τ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
    {E : ℤ → Expansion ℕ A X} {s : ℕ} {x : X} {lab : Fin 2 → A → ℝ}


open Actual.Ancestor.Insert (pair)
open TreeJet (Baseline Consistent table)
open Exchange.Lift (same)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Recovery.Layer.Band.Tree (combine)

variable [Nonempty A] {S T : Finset Site} {q : ℤ}
    {V : (↥S → A) → Direction}

theorem parent (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (hp : ‖p‖ ≤ width m) (hj : 1 ≤ j) (z : κ) (w : (b.outer z).support)
    (lab : Fin 2 → A → ℝ)
    (hE : Baseline E s (-(j:ℤ))) (hc : Consistent E s (-(j:ℤ))) (x : X)
    (V : Recovery.Letter.Word A (j^2) → Direction)
    (hz : Layout.initial p j ⊆ Layout.domain m j) (d : ℕ)
    (hd : Layout.initial p j ⊆ box (combine d m))
    (hs : Lag.sites j (code b.unit (Restore.Terminal.parent m
      (Layout.level F.ratio r i)) w.val.val) ⊆ box d) :
    let v := Restore.Terminal.parent m (Layout.level F.ratio r i)
    let u := code b.unit v w.val.val
    let Q := table hE (Layout.domain m j) x
    Q.law (coarse h hi z w hp lab E s x * center Q
      (V ∘ crop (z := p) (W := box (j^2)) hz)) =
      Lag.normalize lab E s (j-1) u x *
        pair (table hE (box (combine d m)) x).law
          (fun y => (Potential.Posterior.channel h.interior d y).mean (test j u lab hs))
          (V ∘ crop (z := p) (W := box (j^2)) hd) := by
  intro v u Q
  refine transfer (S := Layout.domain m j) (T := box (combine d m)) hE hc x _ _ _ _ _ (fun _ => rfl) ?_
  intro y
  exact coarse_eq h hi hp hj z w lab E s x y d hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
