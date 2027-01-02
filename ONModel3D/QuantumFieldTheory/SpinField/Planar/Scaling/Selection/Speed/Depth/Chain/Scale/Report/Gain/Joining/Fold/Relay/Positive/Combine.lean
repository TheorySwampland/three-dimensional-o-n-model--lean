module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Allocation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Location

/-! Restrict the price comparisons to the calibration box, then take
the direct forecasts back to the whole cylinder. The exterior tests
are obtained on the whole cylinder from the start. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive.Layer

open Critical Reference TreeJet Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox)
open Exchange.Projection (Bounds)
open Restore.Terminal (point_mem parent_mem)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K₀ m N j d D k s : ℕ} {p y : Site} {n : ℤ}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {x : X} {q : Bounds k} {C₀ : Prop}
    (h : Layer m N j d D p) (hc : Meet.Mixing.Interior K)
    (hb : Baseline U s n) (hu : Consistent U s n)
    (hd : 320*width m ≤ D) (hy : ‖p-width m • y‖ ≤ 3*(width m:ℝ))
    {u : A → Direction} {v : Entry.Output A (0,{y}) → Direction}

local notation "S" => box (extentBox m j)
local notation "Z" => Layout.domain m j
local notation "Q" => table hb Z x
local notation "V" => Expense.pointKernel A (Subtype.mk p (point_mem h.place))
local notation "P" => Entry.sample K (0,Singleton.singleton y) (parent_mem h.place hc hd hy)
local notation "T" => h.place.sample hc
local notation "G" => TreeJet.Layout.outer m (j^N) D p
local notation "δ" => Wedge.tolerance k

include hu

set_option maxHeartbeats 1800000 in
theorem combine (hB : TreeJet.Layout.budget m N ≤ K₀)
    (ht : Transferable K K₀ j k q.s δ q.τ Q) (hs : StableLaw K K₀ j k q.s δ q.τ Q)
    (e : Entry.support K (0,{y}) ⊆ S)
    (hf : Trials C₀ q (table hb S x) (h.source.read hc)
      (Expense.pointKernel A ⟨p,h.source.point⟩) (Entry.sample K _ e)
      ↑(TreeJet.Layout.outer m j d p) u v)
    (hh : 10*loss q ≤ q.E) :
    Tested Q T V ↑G k q.s δ q.τ ∧ Tested Q T P ↑G k q.s δ q.τ ∧
      Allocation C₀ q Q T V P u v := by
  have ha := point_test h.place hc hB ht
  have ha' := h.raised hc hB hb ht hd hy
  have hm := h.scope hc hB hb hu ht hs
  have h₀ := Pull.point h.larger A p h.source.point (point_mem h.place)
  have h₁ := Pull.sample h.larger K _ e (parent_mem h.place hc hd hy)
  have h₂ := (h.pull hc).accurate hb hu x h₀ (Pull.empty _) ha.self
  have h₃ := (h.pull hc).accurate hb hu x h₁ (Pull.empty _) ha'.self
  have h₄ := hf.allocate hm h₂ h₃ hh
  exact ⟨ha,ha',h₄.extend hb hu (h.pull hc) h₀ h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive.Layer
