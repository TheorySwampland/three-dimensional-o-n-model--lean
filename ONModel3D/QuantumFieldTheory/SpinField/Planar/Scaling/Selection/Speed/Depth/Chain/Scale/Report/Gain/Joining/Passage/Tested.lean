module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Screened
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Series

/-! Feed a single calibrated series and its grouped initial transition
into the comparison. The terminal bounds at zero and at later depths
are used at the same price. -/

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
open Trial (Whole)

variable {u : Extent m a B d c} {y : Base β K q} {o : Entrance x a₀}
    {τ : Tariff} {e E C R H N : ℝ}

local notation "Y₀" => x.orbit y.respects o.vector
local notation "Z₀" => forcing y.strict y.strict J b s a.j
local notation "Z₁" => y.project Z₀
local notation "X₀" => target x.strict q B u.D Y₀

variable {p Z : ℝ} {hc : Meet.Mixing.Interior K}

def Tested (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A) (a₀ a : Bounds)
    (t : Carrier.Balance.Track A r J b G) (s : List (Stage (Word A m × U)))
    (τ : Tariff) (M L₀ : ℕ) (e E p Z P Q : ℝ) (q : Letters A) : Prop :=
  ∃ y : Base β K q, ∃ x : Process β a t s, ∃ o : Entrance x a₀,
    Certified a y.strict y.strict (rule y.interior 0) J b s ∧
    Decays o.law 256 e E o.potential ∧ Whole o.law o.potential τ.M τ.core τ.start τ.K τ.k τ.c ∧
    TerminalTests o L₀ p Z ∧ Growth.Inspected x L₀ p Z ∧
    Precision.VolumeAt x.strict y.strict (width m) (M+1) P ∧
    ∃ N ≥ M, ∃ z : Calibration.Series β y.interior N Q, x.channel = z.channel

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem series_limit {N : ℕ} {L : ℕ → Channel (width m) A}
    (hl : ∀ i, Meet.Mixing.Interior (L i)) (z : Calibration.Series β hc N Q)
    (hz : L = z.channel) (hm : 0 < m) (hN : 0 < N) :
    (∀ i, Respects β (L i)) ∧ Approaches atTop hl hc := by
  subst L
  exact ⟨z.respects,z.approaches hm hN⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem runs (hm : 1 ≤ m) (hM : 0 < M) (hp : 0 < p) (hZ : 0 < Z) (L₀ : ℕ)
    (hP : 0 < P) (hQ : 0 ≤ Q) (hr : r.kernel = rule hc 0) :
    ∃ C > (0:ℝ), ∀ {q : Letters A},
      Tested β K a₀ a t s τ M L₀ e E p Z P Q q → Run β K a₀ a t s τ M L₀ e E (p/2) C p Z P Q q := by
  have hB : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  obtain ⟨C,hC,ha⟩ := screened_annuli (β := β) (t := t) (s := s) (a := a) (a₀ := a₀) hp hZ L₀
  refine ⟨C,hC,?_⟩
  rintro q ⟨y,x,o,hfit,hf,ht,hg,hi,hv,N,hN,z,hz⟩
  have hands := ha hg
  have hbox : Precision.Volume x.strict y.strict (width m) (M+1) := ⟨P,hP,hv⟩
  have hw := Experiment.words (hbox.boxes hB) hB hM
  obtain ⟨hres,hlim⟩ := series_limit x.interior z hz hm (hM.trans_le hN)
  exact ⟨y,x,o,⟨hfit,hr,hres,hlim,hf,ht,hands,annular_of_words hw y.strict hands⟩,hi,hv,
    Precision.rows_of_series z hQ hr (congrFun hz) hN⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
