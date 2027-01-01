module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Restrict

/-! Average the actual single report over the common input cylinder by marginalizing precisely the leaves of its channel tree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Critical Reference
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window window_iff)
open Carrier (inside splice discrepancy border)
open Meet.Reading (project)
open Meet.Mixing (mean)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical
open Joining.Passage.Prediction (apply apply_bound mean_bound Accurate Probe sample replace)
open Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch)
open Stress.Fixed.Construction.Mesh.Root
open Block (width region index)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Trace (Buffered Fixed pack Packed cells_pack)
open Joining.Passage.Prediction (route charge)
open Carrier.Tier (Route)
open Meet.Taylor (table)
open Recovery.Layer.Band.Tree (push extent child)
open MeasureTheory
open Meet.Mixing.Private (observe array)
open Meet.Erase (inputs rows)

variable {A Y : Type} [Fintype A] {m n H : ℕ} {V I O W T : Finset Site} {E D c κ : ℝ}
    {K : Channel (width m) A}

open Survey (Index Output sites singleDraw draw)

def branch (hc : Meet.Mixing.Interior K) (W : Finset Site) (t : ℕ) (p : Site → Law A) :
    Law (LettersOn A W) :=
  Law.array fun i : ↥W => (push (Meet.Terminal.rule hc))^[t+1] p i.val

variable {Ω : Type} [MeasurableSpace Ω]
    (Y : Signal.Mark → ℕ × Finset Site) (w : List Signal.Mark) (i : Index w)
    (U : Sensor Ω A)
local notation "Z" => Y (w.get i)

theorem single_branch (hc : Meet.Mixing.Interior K) (x : Ω) (z : Output Y w A i) :
    observe U (sites K Y w) (singleDraw K Y w i z) x =
      (branch hc (Z).2 (Z).1 (U.read x)).mass z := by
  let e : ↥(inputs K (Z).2 (Z).1) → ↥(sites K Y w) :=
    fun k => ⟨k.val,Survey.included K Y w i (by
      simp only [Survey.support,mem_insert]
      exact .inr (.inr (.inr k.property)))⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun j : ↥(sites K Y w) => j.val) h)
  have h₁ : (array U (sites K Y w) x).bind (draw K Y w i) =
      (Law.array fun j : ↥(inputs K (Z).2 (Z).1) => U.read x j.val).bind (rows K (Z).2 (Z).1) :=
    Letter.Packet.Sensor.restrict (fun j : ↥(sites K Y w) => U.read x j.val)
      e he (rows K (Z).2 (Z).1)
  exact congrArg (fun p => p.mass z)
    (h₁.trans (Survey.iterated hc (Z).2 (U.read x) (Z).1))

theorem device_branch (hc : Meet.Mixing.Interior K) (x : Ω) (f : Output Y w A i → ℝ) :
    (Survey.device K Y w U x).mean (fun v => f (v i)) =
      (branch hc (Z).2 (Z).1 (U.read x)).mean f := by
  rw [Survey.marginal]
  simp only [single_branch Y w i U hc,Law.mean]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
