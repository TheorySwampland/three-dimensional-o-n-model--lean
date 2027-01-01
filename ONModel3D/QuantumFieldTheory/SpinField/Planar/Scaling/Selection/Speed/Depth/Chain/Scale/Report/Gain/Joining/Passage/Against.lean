module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Observed

/-! The stationary comparison uses one moment schedule for all
subfilters of the physical axis. -/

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

open Joining.Projection (common)
open Spectrum (Base)
open StatisticalMechanics NonGaussian
open Carrier.Contact (Words)

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j j₀ L₀ M N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {p : Letters (Word A m)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type} {l : Filter ι}
    {κ₀ κ δ d E P H : ℝ} {z : Calibration.Series β hc N H} {f : Experiment.Family ι A ν m}
    {c : Seed.Controls}

open Critical
open History (Matches)
open Reflect.Window (Standing)
open Selection.Meet (PositiveScale)

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {a : Parameters} {l' : Filter ℕ} {q' : ℕ → Letters A}
    {w : ℕ → ℝ} {n : ℕ} {v : Letters A} {b₀ : ℝ}
    {H' : ℕ → Reference.Source} {V : ℕ → Reader A} {T : ℕ → Reference.Table A}
    {P' : ℕ → FieldLaw 2}

open Reflect.Actual (Outcome)
open Carrier.Balance (Schedule)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Detector A X}
    {l₀ : Filter ℕ} {y : ℕ → Letters A}

open Carrier.Feedback (NearBound)
open Carrier.Spin.Drive (family spreadLayers)

def MeasuredPair (β : Group3 →* Equiv.Perm A) (l : Filter ℕ) (w : ℕ → ℝ)
    (n : ℕ) (Y : Detector A X) (z : ℕ → ℤ → Letters A)
    (f : ℕ → ℤ → ∀ j, Word A j → ℝ) (y : ℕ → Letters A) (g : ℕ → ∀ j, Word A j → ℝ) : Prop :=
  (Improve l w n Y z (Report.layers y) ∧ Outcome l w n z (Report.layers y)) ∧
    NearBound l w n z (Report.layers y) (family β f) (family β (spreadLayers g))

def StationaryPair (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A)
    (hκ : 0 < κ) (μ : Schedule) (r : Tier.Route A (Word A m))
    (l : Filter ℕ) (w : ℕ → ℝ) (n : ℕ) (Y : Detector A X)
    (q y : ℕ → Letters A) (g : ℕ → ∀ j, Word A j → ℝ) : Prop :=
  ∃ f, Paired β K hκ μ r l q f ∧
    MeasuredPair β l w n Y (fun i _ => q i) (fun i _ => f i) y g

def Compares (K : Channel (width m) A) (v : Letters A) (β : Group3 →* Equiv.Perm A)
    (hκ : 0 < κ) (μ : Schedule) (r : Tier.Route A (Word A m)) (l₀ : Filter ℕ)
    (w : ℕ → ℝ) (y : ℕ → Letters A) (Y : Detector A X)
    (g : ℕ → ∀ j, Word A j → ℝ) : Prop :=
  ∀ {l : Filter ℕ} {q : ℕ → Letters A} {f : ℕ → ∀ j, Word A j → ℝ} {n : ℕ} {b α B : ℝ},
    l ≤ l₀ → 0 < n → 0 < b → Lower v b →
    Report.Track l w K v (fun i _ => q i) b → Report.Track l w K v (Report.layers y) b →
    0 < α → 0 < B → Standing β K r κ α B l w n q f → Paired β K hκ μ r l q f →
    MeasuredPair β l w n Y (fun i _ => q i) (fun i _ => f i) y g

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem Parameters.improve {g₀ : ℕ → ∀ j, Word A j → ℝ}
    (hK : Respects β K) (hm : 1 ≤ m)
    (ht : Matches s J G) (hr : r.kernel = rule hc 0) (hC : Cover.Canonical A r J s)
    (h : ∀ᶠ i in l', a.Realizes ν β K t s (q' i)) (g : Bands β K l' q')
    (hκ : 0 < κ) (hF : ∀ x y, κ ≤ (K.rule x).mass y)
    (hL : ∀ᶠ i in l', Realization K (V i) (H' i) (T i) (P' i) (q' i))
    (ho : ∀ᶠ i in l', Meet.Restart.Tight (V i) ∧ Turns β (V i) ∧ Translation (H' i) ∧ Cubic (H' i))
    (hM : ∀ᶠ i in l', Mirrors (P' i)) (hd : Decorrelation.Cuts l' P')
    (hw : PositiveScale l' w) (hb : 0 < b₀)
    (hq : Report.Track l' w K v (fun i _ => q' i) b₀)
    (hh : Compares K v β hκ (Carrier.Balance.Phase.schedule a.j) r l₀ w y Y g₀)
    (hl : l' ≤ l₀) (hn : 0 < n) (hv : Lower v b₀)
    (hy : Report.Track l' w K v (Report.layers y) b₀) :
    StationaryPair β K hκ (Carrier.Balance.Phase.schedule a.j) r l' w n Y q' y g₀ := by
  obtain ⟨f,α,hα,B,hB,hs,hp⟩ := Parameters.observed n hK hm ht hr hC h g hκ hF hL ho hM hd hw hb hq
  exact ⟨f,hp,hh hl hn hb hv hq hy hα hB hs hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
