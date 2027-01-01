module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Compare

/-! Use the letter law of each realized source for reflection and for
separation. Strictness at indices outside the visiting set follows
from the floor in the given trajectory. -/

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem Parameters.observed (n : ℕ) (hK : Respects β K) (hm : 1 ≤ m)
    (ht : Matches s J G) (hr : r.kernel = rule hc 0) (hC : Cover.Canonical A r J s)
    (h : ∀ᶠ i in l', a.Realizes ν β K t s (q' i)) (g : Bands β K l' q')
    (hκ : 0 < κ) (hF : ∀ x y, κ ≤ (K.rule x).mass y)
    (hL : ∀ᶠ i in l', Realization K (V i) (H' i) (T i) (P' i) (q' i))
    (ho : ∀ᶠ i in l', Meet.Restart.Tight (V i) ∧ Turns β (V i) ∧ Translation (H' i) ∧ Cubic (H' i))
    (hM : ∀ᶠ i in l', Mirrors (P' i)) (hd : Decorrelation.Cuts l' P')
    (hw : PositiveScale l' w) (hb : 0 < b₀)
    (hq : Report.Track l' w K v (fun i _ => q' i) b₀) :
    ∃ f : ℕ → ∀ j, Word A j → ℝ, ∃ α > (0:ℝ), ∃ B > (0:ℝ),
      Standing β K r κ α B l' w n q' f ∧
      Paired β K hκ (Carrier.Balance.Phase.schedule a.j) r l' q' f := by
  have hz (i : ℕ) : Trace.Strict (q' i) := fun S x =>
    (pow_pos hb S.card).trans_le ((hq.floor i 0).entries S x)
  have hl := hL.mono fun _ hi => hi.letter.lower hκ.le hF
  obtain ⟨hf,hg⟩ := Spherical.sampled hK hc hL ho hM hd (u := id) tendsto_id hw n
  obtain ⟨V',α,hα,B,hB,h₁,h₂⟩ := Parameters.visit w n hz hK hm ht hr hC h g hκ hl
    (hf.mono fun _ hi => hi.2) hg
  exact ⟨fun i => canon (hz i) (V' i),α,hα,B,hB,h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
