module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Target

/-! Choose one sufficiently deep restart after fixing the tested annulus.
The chart can grow at any rate along the actual approximation filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Filter Finset MeasureTheory Reference Carrier

open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Carrier.Tier (Slim Respects)

open scoped Classical Topology

open Spectrum (Base)
open StatisticalMechanics NonGaussian

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j j₀ L₀ M N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {p : Letters (Word A m)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type} {l : Filter ι}
    {f : Family ι A ν m} {κ δ : ℝ}

open Growth.Private (Budget frame)
open Joining.Projection (costAt)
open Real (exp)

variable {a : Rates} {y : Base β K q} {z : Calibration.Series β y.interior N a.H}

open Joining.Shield.Layer (Target Mask)
open Growth.Private (Frame)
open History (Disclosure atIndex)

namespace Family

def Shields (f : Family ι A ν m) (l : Filter ι) (t : Balance.Track A r J b G)
    (s : List (Stage (Word A m × U))) (L₀ : ℕ) (d E : ℝ) : Prop :=
  ∀ (i : ℕ) (z : Site) (w n : ℕ), 9*w ≤ 8*n → 4 ≤ n → L₀ ≤ n →
    ∀ᶠ j in l, ∃ a : Experiment.Restart (f.rows j) r.kernel,
      ∀ Q : Ports (a.layout.State A U),
        Target a.layout b s (a.depth+1+i) (Trace.window n z) Q →
          Deep (a.volume t (f.prices j) f.free).experiment.mass Q z w n (costAt d E n)

variable {d E : ℝ}

theorem Shields.test (h : f.Shields l t s L₀ d E) (hf : f.Expands l)
    (i : ℕ) (z : Site) (w n : ℕ) (hw : 9*w ≤ 8*n) (hn : 4 ≤ n) (hl : L₀ ≤ n)
    (Q : ∀ j, Ports (f.trial t j).State)
    (hq : ∀ j N, ∀ a : (f.layout j).Area i N, ∃ u : Mask s.length, Located a b s u (Q j)) :
    ∀ᶠ j in l, Deep (f.trial t j).mass (Q j) z w n (costAt d E n) := by
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box (Trace.window n z)).exists
  filter_upwards [h i z w n hw hn hl,hf.area i N] with j hj ha
  obtain ⟨a,he⟩ := hj
  obtain ⟨u,hu⟩ := hq j N ha
  exact a.deep t (f.prices j) f.free (he _ (hu.target a.embedding a.separate hN))

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
