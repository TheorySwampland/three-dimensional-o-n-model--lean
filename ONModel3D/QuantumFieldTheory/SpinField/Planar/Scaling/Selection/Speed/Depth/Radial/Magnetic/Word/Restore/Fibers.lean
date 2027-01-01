module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Injection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Draw
import Mathlib.Tactic.Ring

/-! Keep the original tag calibration in both factors of the reference pair and once in each marked fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_move_box)
open Recovery.Layer.Band.Tree (extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor)
open Letter.Packet.Field.Annulus (within beyond band)
open QFTInfra.Foundation (Point)
open Survey (Index shell blocks stop thickness extentBox)
open scoped Classical

variable {A : Type} [Fintype A] {m g H N : ℕ} {K : Channel (width m) A}
    {a : Signal.Mark} {x : Site} {y : Point 2}

open Recovery.Letter
open Recovery.Strong.Magnetic (info info_le info_mono)
open Contact (Parcel)
open MeasureTheory

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {j k : ℕ} {w : List Signal.Mark}
    {μ : FieldLaw 2} {U : Reader (A × Tag.Bits)} {δ : ℝ}
    {J : Channel (width m) (A × Tag.Bits)}

local notation "L" => thickness 4 j
local notation "Y" => shell m g L
local notation "V" => surface μ U m g ∘ w.get
local notation "P" => Survey.outcome J Y w U.sensor μ
local notation "Z" => Survey.Record Y w (A × Tag.Bits)

open Survey (sites marker reference referenceMass singleDraw avoids)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Joining.Noise (given_mean)
local notation "T" => sites J Y w

theorem observed_marker (U : Reader (A × Tag.Bits)) (J : Channel (width m) (A × Tag.Bits))
    (w : List Signal.Mark) (i : Index w) (ω : Field 2) :
    observe U.sensor (sites J Y w) (marker J Y Tag.mark w i) ω = read U (w.get i) ω := by
  rw [Survey.finite_observe]
  exact given_mean U.sensor ω (w.get i).1 (Tag.mark (w.get i).2.2)

set_option maxHeartbeats 800000 in
theorem fibers (hc : Meet.Mixing.Interior J) (ht : Meet.Restart.Tight U)
    (hb : 1 < width m) (hg : 0 < g) (hh : 128 ≤ L) (h : Parcel m g k j J w)
    (hm : Product.Markov μ) {b : ℝ} (hB : 0 < b) :
    Survey.Fibers J Y (fun c x => b * Tag.mark c x) w (U.sensor.draw μ)
      P Prod.snd (fun i => (V) i ∘ Prod.fst)
      (referenceMass (K := J) (g := g) (H := L) Tag.mark w (U.sensor.draw μ)) b := by
  refine Survey.project J Y (fun c x => b * Tag.mark c x) w U.sensor μ
    (f := V) hB (fun _ => avoids hc g L _) ?_ (fun _ => surface_integrable ..) ?_
  · intro i
    simp only [referenceMass,Meet.Mixing.mean,reference,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  intro i z
  have hx (ω : Field 2) :
      observe U.sensor T (marker J Y (fun c x => b * Tag.mark c x) w i) ω =
        b * read U (w.get i) ω :=
    ((array U.sensor T ω).mean_const_mul b (marker J Y Tag.mark w i)).trans
      (congrArg (b * ·) (observed_marker (g := g) (j := j) U J w i ω))
  rw [← matched hc ht hb hg hh h hm i z,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω => by dsimp only; rw [hx,mul_left_comm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
