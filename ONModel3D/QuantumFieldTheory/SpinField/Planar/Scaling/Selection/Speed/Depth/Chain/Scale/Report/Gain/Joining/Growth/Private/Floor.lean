module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Transit

/-! A single lower bound from the original channel works on every corrected
layer. The positive tilt is applied before the first reported letter. -/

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

variable {p : Letters (Word B m)}

theorem lower_step (c : Calibration.Series β hc M D₀)
    (hκ : 0 < κ) (h : ∀ w y, κ ≤ (rule hc 0 w).mass y / 2)
    (i : ℕ) (q : Letters B) : Lower ((c.channel i).push q) κ := by
  refine (c.channel i).lower q hκ.le fun v y => ?_
  let w : Word B m := fun z => if hz : z.val ∈ (c.channel i).cell then v ⟨z.val,hz⟩
    else Classical.ofNonempty
  have he : w ∘ Meet.Terminal.cell (c.interior i) = v := by
    funext z
    exact dite_eq_left z.property
  have hh := (h w y).trans (c.half i w y)
  rwa [rule,he] at hh

theorem lower (c : Calibration.Series β hc M D₀)
    (hκ : 0 < κ) (h : ∀ w y, κ ≤ (rule hc 0 w).mass y / 2)
    (hv : entries (q 0) = Trace.outputTable p (rule hc 0))
    (hs : ∀ i, (c.channel i).push (q i) = q (i+1)) : ∀ i, Lower (q i) κ := by
  rintro (_|i)
  · have he : q 0 = (Trace.kernelSensor (rule hc 0)).draw p :=
      entries_injective (hv.trans (Trace.linked (rule hc 0) p).output.symm)
    rw [he]
    exact (Trace.kernelSensor (rule hc 0)).lower p hκ.le fun w i y =>
      (h (w i) y).trans (half_le_self ((rule hc 0 (w i)).positive y).le)
  rw [← hs i]
  exact lower_step c hκ h i (q i)

theorem ground (hv : entries (q 0) = Trace.outputTable p ρ.kernel)
    (hh : Homogeneous p) : Homogeneous (q 0) := by
  have he : q 0 = (Trace.kernelSensor ρ.kernel).draw p :=
    entries_injective (hv.trans (Trace.linked ρ.kernel p).output.symm)
  rw [he]
  exact (Trace.kernelSensor ρ.kernel).homogeneous p Reference.shift
    (fun i => ⟨Reference.measurable_shift i,congrArg MeasureTheory.ProbabilityMeasure.toMeasure (hh i)⟩)
    (fun _ _ _ => rfl)

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
