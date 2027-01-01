module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Graft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Remote.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart
import Mathlib.Tactic.Abel

/-! A local column recognized by ordinary exteriors reads the insertion at every remote probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow

open UniqueCFT.Rigidity.Arc (Jet)
open Letter.Period.Magnetic.Recovery Letter.Period.Magnetic.Recovery.Full
open Finset
open scoped Classical
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ} {η : Wide}
    {n : ℕ} {P : Probes n F q} {R : Family → Jet ℂ n}
    (hc : Chart η P R) (u : Values n (Slot.Mass F q))
local notation "J" => Jet ℂ n

open Network.Flow.Mark (Book Space)
open Network.Flow.Room (Cut)
open Insertion.Tree.Route (sample hit base_printed)
open Insertion.Tree.Route.Remote (left right dropped)
variable [Fintype κ] (b : Book κ) (L H : Space (Jet ℂ n) →ₗ[Jet ℂ n] Jet ℂ n) (D : Module.End (Jet ℂ n) (κ → Jet ℂ n))
    (D₁ : Matrix κ κ (Jet ℂ n)) (hf : Fit F) (he : F.ends = b.ends)
    (hz : b.Printed L D F R) (hu : q < 1/2) (hp : Slot.Placement F (1/3))
local notation "V" => (fun w => L (Insertion.Tree.Branch.base (sample b L H D D₁ 0 F w)))
local notation "W" => root b L H D 0 D₁ (F := F)
local notation "C" => clamp F (Book.entry D)
local notation "I" => Fin F.ends.count × Fin F.ends.count

include hc hf he hz hu hp H D₁ u

theorem witness (hv : ∀ O, Book.Remote F O → Plain O → H (Mark.word J O) = Recovery.pair (P O) u)
    {O : Family} (ho : Book.Remote F O) : W O = Recovery.pair (P O) u := by
  refine Insertion.Tree.Route.Remote.induct hf hp (fun v => W v = Recovery.pair (P v) u)
    (fun v h h' => (root_plain b L H D 0 D₁ hf h' h.legal).trans (hv v h h')) ?_ ho
  intro v a g h hk hd hi he'
  rw [opening b L H D 0 D₁ hf hk he,follow hc u b L H D D₁ hf he hz hu hp h hk,hd]
  refine congrArg (fun z : J => Recovery.pair (P (unmark F.ratio.val F.ratio.property g v)) u - z)
    (sum_congr rfl fun p _ => ?_)
  cases hh : hit 0 g
  · change C p * (V (down F v g p.1) * W (up F v g p.2)) =
      Recovery.pair (P (up F v g p.2)) u * (C p * V (down F v g p.1))
    exact (mul_assoc ..).symm.trans ((mul_comm ..).trans
      (congrArg (· * _) (he' hh p.2)))
  change C p * (W (down F v g p.1) * V (up F v g p.2)) =
    Recovery.pair (P (down F v g p.1)) u * (C p * V (up F v g p.2))
  exact (mul_left_comm ..).trans (congrArg (· * _) (hi hh p.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
