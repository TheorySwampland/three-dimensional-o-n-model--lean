module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Standing

/-! The stationary trial and the adjacent energy estimates are
consequences of a single sequence of corrected experiments. -/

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

open Reflect.Readout (Reflected Separated)
open Reflect.Window (Standing scale)

theorem reference {l : Filter ℕ} (w : ℕ → ℝ) (n : ℕ)
    {z : ℕ → Letters A} {W : ∀ i, Hilbert (z i)} (hz : ∀ i, Trace.Strict (z i))
    (hM : 3 ≤ width m) (hK : 0 ≤ τ.K) (hc₀ : 0 < τ.c) (he : 0 < e) (hd : 0 < d)
    (t : Carrier.Balance.Track A r J b G) (hm : Matches s J G)
    (hr : r.kernel = rule hc 0)
    (h : ∀ᶠ i in l, Reached β a₀ a t s hc τ e E d D (z i) (W i))
    {κ : ℝ} (hκ : 0 < κ) (hh : ∀ᶠ i in l, Homogeneous (z i)) (hl : ∀ᶠ i in l, Lower (z i) κ)
    (hs : ∀ᶠ i in l, K.push (z i) = z i)
    (ht : ∀ᶠ i in l, Symmetric β (z i) ∧ Reflected (z i) β)
    (hc' : 0 < c) (hC : 0 < C) (ha : ∀ᶠ i in l, covers r (z i) c C)
    (hv : Moments l hz W)
    (hg : ∀ σ ∈ Set.Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ J > (0:ℝ), ∀ L : ℝ,
      ∀ᶠ x in Gain.sample l w n L, Separated (z x.1.1) (scale σ x) c J) :
    ∃ α > (0:ℝ), ∃ B > (0:ℝ),
      Standing β K r κ α B l w n z (fun i => canon (hz i) (W i)) ∧
      Paired β K hκ (Carrier.Balance.Phase.schedule a.j) r l z (fun i => canon (hz i) (W i)) := by
  obtain ⟨M,hM',C',L',P,k,c',hc'',hu⟩ := whole_uniform a₀ a t s τ hM hK hc₀ he hd E D
  have hwhole := h.mono fun i hi => hu (hz i) hi
  refine stationary w n hc hr hκ hh hl hs ht hc' hC ha hM' hc'' hwhole hv ?_ hg
  apply updates (a := a) (d := d) (D := D) hz t hr hm
  filter_upwards [h] with i hi
  obtain ⟨x,y,_,_,hx⟩ := hi
  exact ⟨x,y.vector,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
