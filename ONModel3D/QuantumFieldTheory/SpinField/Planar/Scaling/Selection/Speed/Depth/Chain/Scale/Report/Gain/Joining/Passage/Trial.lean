module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Inspection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Source.Initial

/-! The stationary law inherits the original disclosure order and
the uniform constants from the same calibrated microscopic trial. -/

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

theorem floor_of_rule (hκ : 0 < κ) (hf : ∀ w y, κ ≤ (rule hc 0 w).mass y / 2)
    (hfix : K.push q = q) : Lower q κ := by
  rw [← hfix]
  refine K.lower q hκ.le fun v y => ?_
  let w : Word A m := fun i => if hi : i.val ∈ K.cell then v ⟨i.val,hi⟩
    else Classical.ofNonempty
  have hw : w ∘ Meet.Terminal.cell hc = v := by
    funext i
    exact dite_eq_left i.property
  have h₀ := hf w y
  rw [rule,hw] at h₀
  exact h₀.trans (half_le_self ((K.rule v).positive y).le)

variable [l.NeBot]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem trial_fit (hm : 1 ≤ m) (hN : 0 < N) (y : Base β K q)
    (hw : Words atTop h.process.law q) :
    Certified a₁ y.strict y.strict (rule y.interior 0) J b s := by
  have hr := h.budget.matchRule
  have hfloor := h.floor
  rw [hr] at hfloor
  refine Process.stationary h.price h.budget.price h.budget.rate h.budget.cost h.process
    (.of_forall fun i => ?_) hw (z.approaches hm hN) hr y.homogeneous y.strict
    (floor_of_rule h.price hfloor y.fixed) y.fixed
  exact h.evolution.path.inspected i (h.grades i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
