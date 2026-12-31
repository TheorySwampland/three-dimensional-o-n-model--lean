module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Inspection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Retarget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Series

/-! Identify the private history before forming a process. The laws are
the actual pushforwards of the calibrated, homogeneous limiting rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Carrier.Balance.Track B ρ J b G}
    {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {q : ℕ → Letters B} {hq : ∀ j S y, 0 < entries (q j) S y}
    {H : ℕ → Word B m → Law B} {s : List (Stage (Word B m × U))}
    {u : ∀ j, ℕ → (E₀ j).State → Site → U}

open Meet.Terminal (rule)
open Recovery.Letter.Restart.Symmetry (Group3)
open Joining.Projection (common)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {β : Group3 →* Equiv.Perm B} {K : Channel (width m) B} {hc : Meet.Mixing.Interior K}
    {M : ℕ} {D₀ κ δ : ℝ} {c : Calibration.Series β hc M D₀}

structure Path (l : Filter ι) (E₀ : ι → Experiment B m) (t : Balance.Track B ρ J b G)
    (u : ∀ j, ℕ → (E₀ j).State → Site → U)
    (c : Calibration.Series β hc M D₀) (q : ℕ → Letters B) (κ : ℝ) : Prop where
  positive : 0 < κ
  lower : ∀ i, Lower (q i) κ
  homogeneous : Homogeneous (q 0)
  symmetric : ∀ i, Tier.Symmetric β (q i)
  push : ∀ i, (c.channel i).push (q i) = q (i+1)
  records : Records l E₀ t u
  calibrated : ∀ i z w y, Tendsto (fun j => ((E₀ j).rules i z w).mass y) l
    (𝓝 ((rule (c.interior i) 0 w).mass y))
  zero : ∀ n (g : Word B n → ℝ), (∀ y, g y ∈ Set.Icc 0 1) →
    Tendsto (fun j => ∑ w, (E₀ j).mass w * g ((E₀ j).view 0 n w)) l
      (𝓝 (∑ y, entries (q 0) (box n) y * g y))

namespace Path

variable (h : Path l E₀ t u c q κ)

include h in
theorem strict (i : ℕ) : Trace.Strict (q i) :=
  Meet.Reading.positive (h.lower i) h.positive

include h in
theorem invariant (i : ℕ) : Homogeneous (q i) := by
  induction i with
  | zero => exact h.homogeneous
  | succ i ih => rw [← h.push i]; exact (c.channel i).homogeneous ih

include h in
theorem reports (i : ℕ) : Tile.Reports (h.strict i) (h.strict (i+1)) (rule (c.interior i) 0) :=
  Tile.of_push (c.interior i) (h.push i) (h.strict i) (h.strict (i+1))

include h in
theorem prepared : Prepared l E₀ (fun i => rule (c.interior i) 0) :=
  h.records.prepare h.calibrated

theorem aligned (i : ℕ) :
    Aligned l (fun j => frame t i (E₀ j) (u j)) (h.strict i)
      (History.retarget t (rule (c.interior i) 0)) :=
  h.records.aligned h.prepared i (h.prepared.layer_limit (hq := h.strict) h.reports h.zero i)

theorem inspected [l.NeBot] (i : ℕ)
    (hg : Guarded l (fun z => frame t i (E₀ z) (u z)) b s j L₀ d E) :
    Joining.Projection.Inspected (h.strict i) (History.retarget t (rule (c.interior i) 0)) b s j L₀ d E :=
  (h.aligned i).inspected hg

end Path

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
