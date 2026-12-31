module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Entrance
import Mathlib.Tactic.Linarith

/-! Bind the incoming trial to its own dynamics. Its initial potential
provides both the gradient identification and the growth estimate. -/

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

structure Incoming (y : Base β K q) (o : Entrance x a₀) (τ : Tariff) (e E c C : ℝ) : Prop where
  fit : Certified a y.strict y.strict (rule y.interior 0) J b s
  law : r.kernel = rule y.interior 0
  respects : ∀ i, Respects β (x.channel i)
  approaches : Approaches atTop x.interior y.interior
  decays : Decays o.law 256 e E o.potential
  whole : Whole o.law o.potential τ.M τ.core τ.start τ.K τ.k τ.c
  annular : ∀ i, Annular (x.law i) c C
  limit_annular : Annular q c C

theorem Incoming.initial (h : Incoming y o τ e E c C) (he : 0 < e) :
    (Hilbert.sample (x.law 0) (x.strict 0)).law o.vector = 0 :=
  o.centered he (h.decays.mono (by decide) le_rfl le_rfl)

theorem Incoming.fourth (h : Incoming y o τ e E c C) :
    Decays o.law 4 e E o.potential :=
  h.decays.mono (by decide) le_rfl le_rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem Extent.adjacent (u : Extent m a B d c) (hB : 1 < B)
    (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d) (hR : 0 < R) (hH : 0 < H)
    (hτ : 0 ≤ τ.K) (hc₀ : 0 < τ.c) (he : 0 < e) (hM : 64 ≤ M) :
    ∃ N > (0:ℝ), ∀ {q : Letters A} {y : Base β K q} {x : Process β a t s} {o : Entrance x a₀},
      Incoming y o τ e E c C → Supply u x y.strict M H →
      (∀ i, Slim (x.strict i) 64 d (R*(B^3)^i) (x.orbit y.respects o.vector i)) →
      ∀ i, ‖y.root (Spectrum.delta (target x.strict q B u.D (x.orbit y.respects o.vector)) i)‖ ≤
        N*rate B 2 i := by
  obtain ⟨N,hN,hn⟩ := Derivative.adjacent hB a.letter hc hC hd hR hH u.Dpos.le u.short
    (by linarith only [u.Wlarge] : 2*u.D+4 ≤ u.W) u.long
  refine ⟨N,hN,?_⟩
  intro q y x o h ht hv
  have hi := Derivative.actual (y := o) (τ := τ) y.respects h.respects hτ hc₀ he h.whole h.fourth hd
    (B := fun i => R*(B^3)^i)
    (fun i => Balance.slim_lower (hv i) (by decide) (by decide : 2 ≤ 64))
    a.letter (fun i => (x.fit i).lower) hc h.annular
  exact hn x.strict y.strict (fun i => (x.fit i).fine) y.homogeneous
    (x.orbit y.respects o.vector) (by decide : 2 ≤ 32) hM (fun i => (x.fit i).lower) h.fit.lower
    h.annular h.limit_annular hv (x.orbit_center y.respects (h.initial he)) hi ht.near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
