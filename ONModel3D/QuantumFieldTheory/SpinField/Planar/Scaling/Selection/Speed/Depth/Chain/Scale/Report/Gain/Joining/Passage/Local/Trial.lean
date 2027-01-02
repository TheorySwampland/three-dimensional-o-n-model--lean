module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Certified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Covered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Local.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Local.Real

/-! Pass one supplied process to the tests, collar and covers used by the two measurements. -/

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

section

variable (h : Experiment.Supply l f t z s j₀ j L₀ κ₀ κ δ d E p)

local notation "a₀" => common j₀ L₀ h.positive h.budget.price h.budget.rate h.budget.cost
local notation "a₁" => common j L₀ h.price h.budget.price h.budget.rate h.budget.cost

variable [l.NeBot]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
theorem trial_tested_local (hm : 1 ≤ m) (hM : 0 < M) (hN : M ≤ N)
    (hp : Seed.Origin c p) (y : Base β K q)
    (hP : 0 < P) (hv : Precision.LocalAt h.process.strict y.strict (width m) M P) :
    LocalTested β K a₀ a₁ t s (c.tariff A m) M L₀ c.rate c.cost d E P H q := by
  have hB : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  have hw := Experiment.words (hv.boxes hB hP) hB hM
  obtain ⟨F,_,_,ht,hf⟩ := hp
  refine ⟨y,h.process,h.entrance F,trial_fit h hm (hM.trans_le hN) y hw,
    ?_,ht,⟨h.initial_final F,h.final⟩,h.inspected,hv,N,hN,z,rfl⟩
  exact hf.mono c.order le_rfl le_rfl

end

namespace Parameters

variable {a : Parameters} {y : Base β K q}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem LocalSupplied.tests (h : a.LocalSupplied ν t s y) (hm : 1 ≤ m) :
    LocalTested β K a.start a.bound t s (a.seed.tariff A m) a.M a.depth a.seed.rate a.seed.cost
      a.d a.E a.P a.H q := by
  obtain ⟨ι,l,hl,f,N,hN,z,p,H,hp,_,_,hv⟩ := h
  have ho := a.order
  exact trial_tested_local H hm (by omega) hN hp y a.volume hv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem LocalSupplied.collar (h : a.LocalSupplied ν t s y) (hm : 1 ≤ m) :
    ∃ C > (0:ℝ), Collar q a.depth (a.d/2) C := by
  obtain ⟨ι,l,hl,f,N,_,z,p,H,_,hw,_,hv⟩ := h
  have hB : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  have ho := a.order
  exact wide_limit H hw (Experiment.words (hv.boxes hB a.volume) hB (by omega)) y.strict

theorem LocalRealizes.tests (h : a.LocalRealizes ν β K t s q) (hm : 1 ≤ m) :
    LocalTested β K a.start a.bound t s (a.seed.tariff A m) a.M a.depth a.seed.rate a.seed.cost
      a.d a.E a.P a.H q := by
  obtain ⟨_,hu⟩ := h
  exact hu.tests hm

theorem LocalRealizes.collar (h : a.LocalRealizes ν β K t s q) (hm : 1 ≤ m) :
    ∃ C > (0:ℝ), Collar q a.depth (a.d/2) C := by
  obtain ⟨_,hu⟩ := h
  exact hu.collar hm

end Parameters

variable {a : Parameters}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem Parameters.LocalRealizes.covered (h : a.LocalRealizes ν β K t s q)
    (hm : 1 ≤ m) (hr : Cover.Canonical A r J s) :
    covers r q a.d (Cover.price a.depth a.d a.E) := by
  obtain ⟨y,ι,l,hl,f,N,hN,z,p,H,_,_,hs,hv⟩ := h
  have hB : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  have ho := a.order
  exact Cover.actual H hm (by omega) hr y.strict (Experiment.words (hv.boxes hB a.volume) hB (by omega)) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
