module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Trajectory

/-! The same microscopic potential provides the price for the trials
and all the starting moments needed in a fixed finite-order argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open History (Stage Matches predicted)
open Carrier.Contact (Words Follows)
open Carrier.Balance (Book Track NormLE)
open Joining.Projection (Certified Bounds forcing)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j k M C₀ L₀ k₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {q : Letters A} {W : Hilbert q} {d D c C K₀ c₀ : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric)

variable {β : Group3 →* Equiv.Perm A}

open Trial (Whole)
open History (single initial)
open Tier (zeroMean)
open Seed (Tariff)

variable {a₀ : Bounds} {τ : Tariff} {e E : ℝ}


open Joining.Projection (firstRate firstPrice firstRate_pos)
open Tier (Slim Respects)

variable {x : Process β a t s} {y : Entrance x a₀} {hK : Respects β K}
local notation "d₀" => firstRate a₀ 2 e
local notation "B₀" => firstPrice a₀ (Word A m) U s.length 2 e E

theorem Entrance.centered (y : Entrance x a₀)
    (he : 0 < e) (hf : Decays y.law 2 e E y.potential) :
    (Hilbert.sample (x.law 0) (x.strict 0)).law y.vector = 0 :=
  y.fit.initial_zero he hf

theorem Entrance.slim (y : Entrance x a₀)
    (he : 0 < e) (hk : 2 ≤ k) (hf : Decays y.law (2*k) e E y.potential) :
    Slim (x.strict 0) k (firstRate a₀ k e) (firstPrice a₀ (Word A m) U s.length k e E) y.vector := by
  simpa only [Entrance.vector,History.initial,List.length_map] using! y.fit.first_slim he hk hf

theorem Entrance.reached (y : Entrance x a₀)
    (hi : ∀ i, Respects β (x.channel i)) (hq' : Symmetric β q) {hq : Trace.Strict q}
    (hw : Words atTop x.law q) (hk : Approaches atTop x.interior hc)
    (hr : r.kernel = rule hc 0) (hs : Certified a hq hq (rule hc 0) J b s)
    (he : 0 < e) (hd : 0 < d) (hf : Decays y.law 4 e E y.potential)
    (ht : Whole y.law y.potential τ.M τ.core τ.start τ.K τ.k τ.c)
    (hy : ∀ i, Slim (x.strict i) 2 d D (x.orbit hK y.vector i))
    (hl : Follows atTop x.law q (x.orbit hK y.vector) W) :
    Reached β a₀ a t s hc τ e E (min d₀ (restoreRate d (a.decay 2)))
      (max B₀ (restoreCost D (a.decay 2) (2*a.amount A U m s.length 2))) q
      (restore hq' hK W (forcing hq hq J b s a.j)) :=
  ⟨x,y,ht,hf.mono (by decide) le_rfl le_rfl,Process.orbit_output hi hq' hw hk hr hs
    (firstRate_pos a₀ le_rfl he) hd (y.slim he le_rfl hf) hy hl⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
