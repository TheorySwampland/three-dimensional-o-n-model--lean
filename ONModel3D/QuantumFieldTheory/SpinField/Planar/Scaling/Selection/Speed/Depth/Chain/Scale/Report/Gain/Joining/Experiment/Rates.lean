module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Source.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Source

/-! All numerical choices precede the real parameter. In particular the
cylinder comparison constant does not depend on the limiting letter law. -/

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

structure Rates where
  seed : Seed.Controls
  M : ℕ
  depth : ℕ
  d : ℝ
  E : ℝ
  H : ℝ
  L : ℕ
  η : ℝ
  C : ℝ
  F : ℝ
  order : 1025 ≤ M
  large : 4 ≤ depth
  rate : 0 < d
  cost : 0 < E
  rows : 0 ≤ H
  small : 0 < η
  size : 0 ≤ C
  cap : 2*L*C*η ≤ 1
  capacity : 0 ≤ F

def Rates.price (a : Rates) := max (a.F * exp 1 / a.η) (2/a.η)

theorem Rates.positive (a : Rates) : 0 < a.price :=
  (div_pos zero_lt_two a.small).trans_le (le_max_right _ _)

structure Screens (f : Family ι A ν m) (l : Filter ι) (t : Balance.Track A r J b G)
    (s : List (Stage (Word A m × U))) (L₀ : ℕ) (d E : ℝ) : Prop where
  first : Initial l (f.initial t) s L₀ d E
  last : Last l (f.initial t) b L₀ d E
  wide : ∀ i : ℕ, ∀ {w n : ℕ}, 9*w ≤ 8*n → 4 ≤ n → L₀ ≤ n →
    ∀ᶠ u in l, Deep (f.trial t u).mass
      ((frame t i (f.trial t u) (f.record t u)).terminal b) 0 w n (costAt d E n)
  stages : ∀ i, Passage.Cover.Screen l
    (fun u => frame t i (f.trial t u) (f.record t u)) s L₀ d E
  intervals : Growth.Screens l (f.trial t) L₀ d E

theorem Screens.guards {d E : ℝ} (h : Screens f l t s L₀ d E)
    (j : ℕ) (hd : History.Disclosure (b ∘ Prod.snd) s) (hl : 4 ≤ L₀) (i : ℕ) :
    Growth.Private.Guarded l (fun u => frame t i (f.trial t u) (f.record t u)) b s j L₀ d E := by
  refine follow j hd hl (h.stages i) ?_
  intro w n hw hn hL
  exact h.wide i (by omega) hn hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
