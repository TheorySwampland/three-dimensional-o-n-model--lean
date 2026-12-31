module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Trial

/-! The spherical annulus admits a concentric cubical collar of
ratio eight ninths. This final observation is needed only on the
positive steps of the calibrated sequence. -/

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

variable (h : Experiment.Supply l f t z s j₀ j L₀ κ₀ κ δ d E p)

local notation "a₀" => common j₀ L₀ h.positive h.budget.price h.budget.rate h.budget.cost
local notation "a₁" => common j L₀ h.price h.budget.price h.budget.rate h.budget.cost

open Joining.Projection (costAt historyLaw)
open Real (exp)

def Wide (f : Experiment.Family ι A ν m) (l : Filter ι)
    (t : Carrier.Balance.Track A r J b G) (L₀ : ℕ) (d E : ℝ) : Prop :=
  ∀ i : ℕ, ∀ {w n : ℕ}, 9*w ≤ 8*n → 4 ≤ n → L₀ ≤ n →
    ∀ᶠ u in l, Deep (f.trial t u).mass
      ((Growth.Private.frame t i (f.trial t u) (f.record t u)).terminal b)
      0 w n (costAt d E n)

def Collar (q : Letters A) (L₀ : ℕ) (d E : ℝ) : Prop :=
  ∀ {w n N : ℕ}, 9*w ≤ 8*n → 4 ≤ n → L₀ ≤ n → ∀ hn : n ≤ N,
    discrepancy q (Critical.Cut.box_subset hn) (box w) ≤ E*exp (-(d*n))

variable [l.NeBot]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
theorem wide_step (hx : Wide f l t L₀ d E) (i : ℕ)
    {w n R : ℕ} (hw : 9*w ≤ 8*n) (hn : 4 ≤ n) (hl : L₀ ≤ n) (hr : n ≤ R) :
    discrepancy (h.process.law (i+1)) (Critical.Cut.box_subset hr) (box w) ≤ costAt d E n := by
  have hf := h.process.fit i
  have hu := (Joining.Projection.reports hf.reports hf.output R).mean
  refine Derivative.splice (h.process.strict (i+1)) hu (by omega : w ≤ n) hr (.inr ?_)
  exact h.evolution.terminal i hr (hx i (w := w) (n := n) hw hn hl)

set_option maxRecDepth 4096 in
theorem wide_limit (hx : Wide f l t L₀ d E)
    (hw : Words atTop h.process.law q) (hq : Trace.Strict q) :
    ∃ C > (0:ℝ), Collar q L₀ (d/2) C := by
  obtain ⟨B,hB,hb⟩ := Carrier.power_decay 3 h.budget.rate
  refine ⟨E*B,mul_pos h.budget.cost hB,?_⟩
  intro w n R hw' hn hl hr
  have ht := (discrepancy_limit hw hq hr w).comp (tendsto_add_atTop_nat 1)
  refine le_trans (le_of_tendsto ht (.of_forall fun i => wide_step h hx i hw' hn hl hr)) ?_
  rw [costAt,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb _ (Nat.cast_nonneg n)) h.budget.cost.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
