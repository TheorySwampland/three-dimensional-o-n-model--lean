module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Incoming
import Mathlib.Tactic.Linarith

/-! The clipped target and both estimates refer to one orbit.
The 32nd moment error is used to compare the eighth moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Carrier.Tier (Slim Respects)
open Joining.Projection (Certified Bounds forcing)
open Joining.Transport (rate target allowance)
open Real (log)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m M n L₀ : ℕ} {a₀ a : Bounds} {K : Channel (width m) A}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A}
    {x : Process β a t s} {B d c P Q : ℝ}

open Spectrum (Base Band)
open Seed (Tariff)
open Trial (Whole)

variable {u : Extent m a B d c} {y : Base β K q} {o : Entrance x a₀}
    {τ : Tariff} {e E C R H N : ℝ}

local notation "Y₀" => x.orbit y.respects o.vector
local notation "Z₀" => forcing y.strict y.strict J b s a.j
local notation "Z₁" => y.project Z₀
local notation "X₀" => target x.strict q B u.D Y₀

open Joining.Transport (spatial expense)

local notation "L₁" => allowance d R H
local notation "f₁" => spatial a 32 B u.W
local notation "F₁" => expense a A U m s.length 32 B L₁ H u.T

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem Incoming.estimate (h : Incoming y o τ e E c C) (ht : Supply u x y.strict M H)
    (hB : 1 < B) (he : 0 < e) (hd : 0 < d) (hR : 0 ≤ R) (hH : 0 < H)
    (hM : 1025 ≤ M)
    (hv : ∀ i, Slim (x.strict i) 64 d (R*(B^3)^i) (Y₀ i))
    (hg : ∀ i, ‖y.root (Spectrum.delta X₀ i)‖ ≤ N*rate B 2 i) :
    Comparison.Estimate y x.strict Y₀ Z₁ 8 M B u.D H L₁ d R f₁ F₁ N := by
  have hL := Joining.Transport.allowance_pos hd hR hH
  have hD : 15*log B ≤ d*u.D := by linarith only [Real.log_pos hB,u.short]
  have hz := h.initial he
  have ha := Joining.Transport.accurate (V := Y₀) ht.inner hB (by decide : 2 ≤ 32) (by omega)
    hd hR hH.le u.Dpos.le hD hv (x.orbit_center y.respects hz)
  have hu := Joining.Transport.transported (x := x) (v := o.vector) (M := M) (k := 32)
    h.law h.fit y.fixed y.respects y.symmetric hB (by decide) hM u.Dpos.le u.Wlarge u.rest
    hH.le u.Tpos.le hL.le ha ht.coarse u.outer
  exact measurements (v := o.vector) (y := y) (k := 8) (M := M)
    h.respects (by decide) hB hd hR hH.le u.Dpos.le hD (by omega) hz ht.inner hv hu hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
