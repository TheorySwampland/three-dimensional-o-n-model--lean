module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Input

/-! Keep the same constants for the projected mean and the lifted packet on the full panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {s k r n N M : ℕ} {v : Site} {d D c B δ : ℝ} {H : ℕ → Layers A}

open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop atSite Sees chart localChart table_crop add_inside neg_inside)
open Chain.Scale.Report.Gain (ReadsOn)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)

local notation "τ" => StatisticalMechanics.move


open Energy (Budget near ceiling premium reserve)
open Word.Survey (Sheet innerSheet)
local notation "P₀" => table

variable {hq : ∀ S y, 0 < entries q S y}
    {f : Word A (2*N) → ℝ} {h : τ v (box (4*N)) ⊆ box M}

variable (hq)
open WordJet.Refine (project)

theorem packet_near (hb : Budget q H k r d D) (hm : 4*N ≤ M)
    (h : τ v (box (4*N)) ⊆ box M) :
    BoundedJet (table q hq (box M)) k 32 (ceiling k M D) (near H N ∘ crop h) :=
  lifted (table_crop hq hb.homogeneous h).mean
    (hb.near hq (by decide) (by unfold reserve; omega) hm)

theorem packet_product (hb : Budget q H k r d D) (hm : 4*N ≤ M)
    (h : τ v (box (4*N)) ⊆ box M) (hf : ∀ y, |f y| ≤ 1) :
    BoundedJet (table q hq (box M)) k 16 (ceiling k M D)
      (fun y => near H N (crop h y) * test f (crop h y)) := by
  refine ((packet_near hq hb hm h).product (r := 16) (B := 1) (g := test f ∘ crop h) ?_).mono (mul_one _).le
  exact unit_bound _ _ _ (u := fun y => f (innerSheet N (crop h y))) fun _ => hf _

theorem packet_conditional (hb : Budget q H k r d D) (hm : 4*N ≤ M)
    (h : τ v (box (4*N)) ⊆ box M) (hf : ∀ y, |f y| ≤ 1) :
    BoundedJet (table q hq (box M)) k 16 (tariff k M D)
      (conditional (entries q (box M)) (Lattice.curtain N ∘ crop h)
        (near H N ∘ crop h) (test f ∘ crop h)) := by
  rw [mean_eq hq hb.homogeneous]
  exact lifted (table_crop hq hb.homogeneous h).mean
    (conditional_price hq hb (by decide) (by omega) hm hf)

theorem packet_center (hb : Budget q H k r d D) (hm : 4*N ≤ M)
    (h : τ v (box (4*N)) ⊆ box M) (hf : ∀ y, |f y| ≤ 1) :
    BoundedJet (table q hq (box M)) k 8 (1+tariff k M D)
      (centeredTest (table q hq (box M)) (Lattice.curtain N ∘ crop h)
        (near H N ∘ crop h) (test f ∘ crop h)) := by
  rw [← packet_eq hq hb.homogeneous]
  exact lifted (table_crop hq hb.homogeneous h).mean
    (packet_price hq hb (by decide) (by omega) hm hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
