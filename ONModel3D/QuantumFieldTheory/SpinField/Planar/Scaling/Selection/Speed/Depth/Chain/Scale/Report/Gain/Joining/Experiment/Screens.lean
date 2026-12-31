module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Shields
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Tests

/-! The same geometric screening theorem controls the entire sequence,
including the initial singleton and arbitrary pairs of layers. -/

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

variable {d E : ℝ}

theorem Shields.screens (h : f.Shields l t s L₀ d E) (hf : f.Expands l)
    (hs : Disclosure (b ∘ Prod.snd) s) : Screens f l t s L₀ d E := by
  constructor
  · intro a ha S z n hn hl
    obtain ⟨u,rfl⟩ := stage_index ha
    exact h.test hf 0 z 0 n (by omega) hn hl _ fun j _ hv =>
      ⟨_,(f.rows j).located_first t (f.prices j) f.free hv hs u S⟩
  · intro w n hw hn hl
    exact h.test hf 0 0 w n (by omega) hn hl _ fun j _ hv =>
      ⟨_,(f.rows j).located_start t (f.prices j) f.free hv s⟩
  · intro i w n hw hn hl
    exact h.test hf (i+1) 0 w n hw hn hl _ fun j _ hv =>
      ⟨_,(f.rows j).located_last t (f.prices j) f.free hv s⟩
  · intro i a ha S z w n hw hn hl
    obtain ⟨u,rfl⟩ := stage_index ha
    exact h.test hf (i+1) z w n (by omega) hn hl _ fun j _ hv =>
      ⟨_,(f.rows j).located_fine t (f.prices j) f.free hv hs u S⟩
  intro i k w n hw hn hl
  exact h.test hf (i+k+1) 0 w n (by omega) hn hl _ fun j _ hv =>
    ⟨_,(f.rows j).located_interval t (f.prices j) f.free hv s⟩

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
