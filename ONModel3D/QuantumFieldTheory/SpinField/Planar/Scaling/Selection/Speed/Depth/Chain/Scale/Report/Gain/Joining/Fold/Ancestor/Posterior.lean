module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Write the backward prediction on the output alphabet using the true posterior on the larger input box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)

variable {X Y Z : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X → Law Y)
    {k d : ℕ} {q : Law Y} {c : Y → Z}
    {W : X → Direction} {V : Y → Direction} {L : X × Y → Direction}
    {f : Y → ℝ} {A B E H M N P : ℝ}

def reverseStep (W g : X → Direction) (y : Y) :=
  average univ (p.posterior K y).mass (fun x => W x * g x) *
    (average univ (p.posterior K y).mass W)⁻¹

theorem reverse_lift (W g : X → Direction) :
    conditional (jointWeight p K) Prod.snd (W ∘ Prod.fst) (g ∘ Prod.fst) =
      reverseStep p K W g ∘ Prod.snd := by
  funext z
  rw [conditional,given_output,given_output]
  rfl

def blockMean (K : X → Law Y) (f : Y → ℝ) (x : X) : Direction :=
  C ((K x).mean f)

def liftedCost (c : Y → Z) (W : X → Direction) (V : Y → Direction)
    (L F : X × Y → Direction) :=
  error (jointWeight p K) Prod.snd (c ∘ Prod.snd) (W ∘ Prod.fst) (V ∘ Prod.snd) L F

theorem forward_gap (h : Independent K c f)
    (hq : ∀ g, (attach p K).mean (g ∘ Prod.snd) = q.mean g)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ y, constantCoeff (V y) = 1)
    (hl : ∀ z w : X × Y, c z.2 = c w.2 → L z = L w) :
    (fun y => conditional q.mass c V (fun t => C (f t)) y -
      conditional q.mass c V (reverseStep p K W (blockMean K f)) y) ∘
        (Prod.snd : X × Y → Y) =
      fun z => liftedCost p K c W V L (fun w => C (f w.2)) z -
        liftedCost p K c W V L (blockMean K f ∘ Prod.fst) z := by
  let F := fun t => C (f t)
  let G := blockMean K f
  have he := funext (pass_output p K h hw (V := V ∘ Prod.snd) (fun z => hv z.2) hl)
  have hh : (fun z => conditional (attach p K).mass (c ∘ Prod.snd) (V ∘ Prod.snd)
        (F ∘ Prod.snd) z -
      conditional (attach p K).mass (c ∘ Prod.snd) (V ∘ Prod.snd)
        (conditional (jointWeight p K) Prod.snd (W ∘ Prod.fst) (G ∘ Prod.fst)) z) =
      fun z => liftedCost p K c W V L (F ∘ Prod.snd) z -
        liftedCost p K c W V L (G ∘ Prod.fst) z := he
  rw [reverse_lift,conditional_pull hq,conditional_pull hq] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
