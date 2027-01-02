module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the genuine one-layer channel and the parent reciprocal exactly at the neighboring time. -/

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


open Recovery.Layer.Band.Tree (combine)
open Restore.Terminal (point_mem parent_mem reserve parent_dist)

variable [Nonempty A]

theorem coarse_eq (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (hp : ‖p‖ ≤ width m) (hj : 1 ≤ j)
    (z : κ) (w : (b.outer z).support) (lab : Fin 2 → A → ℝ)
    (E : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) (y : Site → A) (d : ℕ)
    (hs : Lag.sites j (code b.unit (Restore.Terminal.parent m
      (Layout.level F.ratio r i)) w.val.val) ⊆ box d) :
    let v := Restore.Terminal.parent m (Layout.level F.ratio r i)
    let u := code b.unit v w.val.val
    coarse h hi z w hp lab E s x (view (Layout.domain m j) y) =
      C ((Potential.Posterior.channel h.interior d (view (box (combine d m)) y)).mean
        (test j u lab hs)) * Lag.normalize lab E s (j-1) u x := by
  intro v u
  let Z := fun a => point 0 v (w.val.val.outer a)
  have ht (a) : TreeJet.Entry.support K (Exchange.Lift.single (Z a)) ⊆ Layout.domain m j :=
    parent_mem ((h.plan.zone i hi).foot (Flow.Pattern.inverted_high w.val a).2.le)
      h.interior (reserve (h.plan.zone i hi)) (parent_dist hp _ _)
  have he := block Z (present w.val.val hs) ht (separate h hi z w)
    (fun a => lab (w.val.val.label a))
    (fun _ => Relay.Positive.divisor lab E s (-(j:ℤ)+1) x (height b.unit v)) y
  have hu : test j u lab hs = (fun a => ∏ t : Fin w.val.val.length,
      lab (w.val.val.label t) (a ⟨Z t,present w.val.val hs t⟩)) :=
    funext (test_product w.val.val hs lab)
  rw [hu,normalize,show -((j-1:ℕ):ℤ) = -(j:ℤ)+1 by omega]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
