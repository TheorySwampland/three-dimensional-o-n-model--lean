module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Graft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Remote.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart
import Mathlib.Tactic.Abel

/-! Follow the side carrying a local word through all the surrounding marks in a remote test. -/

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

include hf hz hu H D₁ in
theorem carrier {O : Family} (ho : Book.Remote F O) (Y : Slot.Local F q) :
    V (join O Y.val) = R (join O Y.val) :=
  base_printed b L H D D₁ 0 hz hf (ho.join hf hu Y.property)
    (Slot.tuned_join F ho.tuned Y.property.2.1)

include hc hf he hz hu hp H D₁ u

theorem follow {O : Family} {g : Sphere} {m : ℕ} {a : Fin O.1}
    (ho : Book.Remote F O) (hk : Cut F.protect F.ratio.val O g m a) :
    Recovery.pair (P O) u = Recovery.pair (P (unmark F.ratio.val F.ratio.property g O)) u -
      ∑ p : I, Recovery.pair (P (if hit 0 g then down F O g p.1 else up F O g p.2)) u *
        (C p * (if hit 0 g then V (up F O g p.2) else V (down F O g p.1))) := by
  refine probe hc u O (unmark F.ratio.val F.ratio.property g O)
    (fun p : I => if hit 0 g then down F O g p.1 else up F O g p.2)
    (fun p => C p * (if hit 0 g then V (up F O g p.2) else V (down F O g p.1))) ?_
  intro Y
  have ht := carrier b L H D D₁ hf hz hu (O := O) ho Y
  have hd := carrier b L H D D₁ hf hz hu (dropped hk ho) Y
  rw [← ht,← hd,graft b L H D 0 D₁ hf hk he hu ho Y.property]
  refine congrArg (fun z : J => V (join (unmark F.ratio.val F.ratio.property g O) Y.val) - z)
    (sum_congr rfl fun p _ => congrArg (· * _) ?_)
  cases hh : hit 0 g
  · exact carrier b L H D D₁ hf hz hu (right hk ho hf hp hh p.2) Y
  exact carrier b L H D D₁ hf hz hu (Insertion.Tree.Route.Remote.left hk ho hf hp hh p.1) Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
