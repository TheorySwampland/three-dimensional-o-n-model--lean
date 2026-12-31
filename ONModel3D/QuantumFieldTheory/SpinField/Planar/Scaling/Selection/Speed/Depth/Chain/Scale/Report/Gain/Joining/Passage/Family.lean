module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Eventual

/-! One representative on each visited index supplies both sides
of the stationary estimate used in the comparison with moving data. -/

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
open History (Matches)
open Tier (Symmetric)

variable {l : Filter ℕ} {z : ℕ → Letters A} {τ : Tariff}
    {hc : Meet.Mixing.Interior K} {e E p Z C κ : ℝ}

open Reflect.Readout (Reflected Separated)
open Reflect.Window (Standing scale)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem from_trials (w : ℕ → ℝ) (n : ℕ) (hz : ∀ i, Trace.Strict (z i))
    (hK : Respects β K) (hm : 1 ≤ m) (hM : 1025 ≤ M)
    (hτ : 0 ≤ τ.K) (hc₀ : 0 < τ.c) (he : 0 < e)
    (hp : 0 < p) (hZ : 0 < Z) (hP : 0 < P) (hQ : 0 ≤ Q)
    (ht : Matches s J G) (hr : r.kernel = rule hc 0)
    (h : ∀ᶠ i in l, Tested β K a₀ a t s τ M L₀ e E p Z P Q (z i)) (g : Bands β K l z)
    (hκ : 0 < κ) (hl : ∀ᶠ i in l, Lower (z i) κ)
    (hf : ∀ᶠ i in l, Reflected (z i) β)
    (hc' : 0 < c) (hC : 0 < C) (ha : ∀ᶠ i in l, covers r (z i) c C)
    (hg : ∀ σ ∈ Set.Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ J > (0:ℝ), ∀ L : ℝ,
      ∀ᶠ x in Gain.sample l w n L, Separated (z x.1.1) (scale σ x) c J) :
    ∃ V : ∀ i, Hilbert (z i), ∃ α > (0:ℝ), ∃ B > (0:ℝ),
      Standing β K r κ α B l w n z (fun i => canon (hz i) (V i)) ∧
      Paired β K hκ (Carrier.Balance.Phase.schedule a.j) r l z (fun i => canon (hz i) (V i)) := by
  obtain ⟨α,hα,L,hL,hu⟩ := realized_eventually hK hm hM hτ hc₀ he hp hZ hP hQ hr h g
  have hb := h.mono fun _ hi => hi.base
  exact concludes w n hz (by unfold width; omega) hτ hc₀ he hα hL t ht hr hu g hκ
    (hb.mono fun _ hi => hi.homogeneous) hl (hb.mono fun _ hi => hi.fixed)
    ((hb.mono fun _ hi => hi.symmetric).and hf) hc' hC ha hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
