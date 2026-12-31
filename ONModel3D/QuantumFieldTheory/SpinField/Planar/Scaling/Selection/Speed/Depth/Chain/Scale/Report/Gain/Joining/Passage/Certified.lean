module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Trial

/-! A single grouped potential supplies the input of the real trial,
including the high moment required by its long orbit. -/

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

variable [l.NeBot]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
theorem trial_tested (hm : 1 ≤ m) (hM : 0 < M) (hN : M ≤ N)
    (hp : Seed.Origin c p) (y : Base β K q)
    (hP : 0 < P) (hv : Precision.VolumeAt h.process.strict y.strict (width m) (M+1) P) :
    Tested β K a₀ a₁ t s (c.tariff A m) M L₀ c.rate c.cost d E P H q := by
  have hB : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  have hbox : Precision.Volume h.process.strict y.strict (width m) (M+1) := ⟨P,hP,hv⟩
  have hw := Experiment.words (hbox.boxes hB) hB hM
  obtain ⟨F,_,_,ht,hf⟩ := hp
  refine ⟨y,h.process,h.entrance F,trial_fit h hm (hM.trans_le hN) y hw,
    ?_,ht,⟨h.initial_final F,h.final⟩,h.inspected,hv,N,hN,z,rfl⟩
  exact hf.mono c.order le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
