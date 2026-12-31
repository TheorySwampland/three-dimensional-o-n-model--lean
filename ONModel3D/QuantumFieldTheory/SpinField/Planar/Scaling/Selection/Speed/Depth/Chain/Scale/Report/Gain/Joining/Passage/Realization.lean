module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Estimation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Limit

/-! Fix both output constants before selecting a stationary law,
its incoming process or the initial realization of the trial. -/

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

open Carrier.Contact (Words)

variable {g G₀ : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem Extent.realizations (u : Extent m a B d c) (hB : 1 < B)
    (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d) (hR : 0 < R) (hH : 0 < H)
    (hτ : 0 ≤ τ.K) (hc₀ : 0 < τ.c) (he : 0 < e) (hM : 1025 ≤ M)
    (n : ℕ) (hg : 0 < g) (hG : 0 < G₀) :
    ∃ α > (0:ℝ), ∃ L > (0:ℝ), ∀ {q : Letters A} {y : Base β K q}
      {x : Process β a t s} {o : Entrance x a₀},
      Incoming y o τ e E c C → Supply u x y.strict M H →
      (∀ i, Slim (x.strict i) 64 d (R*(B^3)^i) (x.orbit y.respects o.vector i)) →
      Words atTop x.law q → Band y 8 n g G₀ →
      ∃ W, Realized β a₀ a t s y.interior τ e E α L q W := by
  obtain ⟨N,hN,hn⟩ := u.adjacent (K := K) (β := β) (t := t) (s := s) (a₀ := a₀) (E := E)
    hB hc hC hd hR hH hτ hc₀ he (by omega : 64 ≤ M)
  have hf := Joining.Transport.spatial_pos a (by decide : 0 < 32) hB u.Wnn
  have hL := Joining.Transport.allowance_pos hd hR.le hH
  have hF := Joining.Transport.expense_pos a A U m s.length (by decide : 0 < 32)
    hB hL.le hH.le u.Tpos.le
  obtain ⟨α,hα,L,hL',hpass⟩ := Comparison.passes m n hB hg hG u.Dpos hH.le hd hR.le hf
    hF.le hN.le (by decide : 2 ≤ 8) (by omega : 32*8 ≤ M) L₁
  refine ⟨α,hα,L,hL',?_⟩
  intro q y x o h ht hv hw hb
  obtain ⟨W,hW⟩ := hpass hb (h.estimate ht hB he hd hR.le hH hM hv (hn h ht hv))
  exact ⟨_,o.reaches (y := y) h.respects hw h.approaches h.law h.fit he hα
    h.fourth h.whole hW⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
