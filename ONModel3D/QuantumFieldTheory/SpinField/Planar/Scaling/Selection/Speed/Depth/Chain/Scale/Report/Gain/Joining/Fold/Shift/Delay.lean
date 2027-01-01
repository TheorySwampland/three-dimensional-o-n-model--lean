module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Energy.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Energy.Narrow

/-! The large exterior sees only the long energy tail and two changes of finite observation. -/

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

def delay (k N M : ℕ) (d D c B : ℝ) :=
  error (Energy.discrepancy k N M d D) (tariff k M D)
    (drift N k B c (ceiling k M D)) (Energy.outside k M D) (premium k M D)

set_option maxHeartbeats 1200000 in
theorem delay_bound (hb : Budget q H k r d D) (hs : Screen q hq c B)
    (hc : 0 < c) (hB : 0 ≤ B) (hn : 32 ≤ N) (hm : 32*N ≤ M) (hv : ‖v‖ ≤ 1)
    (h : τ v (box (4*N)) ⊆ box M) (hf : ∀ y, |f y| ≤ 1) :
    BoundedJet (table q hq (box M)) k 2 (delay k N M d D c B)
      (conditional (entries q (box M)) (outer M) (Marginal.weight H M)
        (packet q hq H f ∘ crop h)) := by
  have hm' : 4*N ≤ M := by omega
  have h₀ := Energy.ceiling_one k M hb.positive
  have h₁ : τ v (box N) ⊆ Energy.sites M := move_inside (unit_site hv) (by omega)
  rw [packet_eq hq hb.homogeneous]
  exact projected (p := table q hq (box M)) (c := band N v)
    (a := Lattice.curtain N ∘ crop h) (b := outer M) (W := Marginal.weight H M)
    (K := Energy.near H N ∘ crop h) (V := Energy.rest H h) (F := test f ∘ crop h)
    (sees_curtain (h := h)) (sees_outer hv hn hm)
    (fun _ => Energy.near_one ..) (Energy.rest_same H h h₁)
    (packet_center hq hb hm' h hf) (packet_conditional hq hb hm' h hf)
    (hb.difference hq hm' h) (hb.rest hq (by decide) (by unfold reserve; omega) hm' h)
    (hs.localize hc hB hn hm hv (by decide) (by decide) h₀
      (packet_product hq hb hm' h hf) (Energy.product_narrow (h := h) hv H f))
    (hs.localize hc hB hn hm hv (by decide) (by decide) h₀
      (packet_near hq hb hm' h) (Energy.narrow (h := h) hv H))
    (hb.inverse hq (by decide) (by unfold reserve; omega) (le_refl M) (outer M))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
