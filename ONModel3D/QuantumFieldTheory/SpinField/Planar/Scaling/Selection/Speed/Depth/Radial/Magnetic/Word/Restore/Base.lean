module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Layer
import Mathlib.Tactic.Ring

/-! The final report keeps exactly the ring letters. An exterior test may include an arbitrary bounded function of this report. -/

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

variable {A Y : Type} [Fintype A] {m n H : ℕ} {V I O W T : Finset Site} {E D c κ : ℝ}
    {K : Channel (width m) A}

def direct (A : Type) (hr : W ⊆ V) : Report (LettersOn A V) (LettersOn A W) :=
  fun h x => h (project hr x)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {u : Site}

theorem base (hp : Strict p) (hh : Homogeneous p) (ha : Joining.Passage.Annular p c D)
    (hH : 4 ≤ H) (hr : Survey.ring u H ⊆ V)
    (hi : I ⊆ window H u) (ho : O ⊆ V \ window (H/2) u) :
    Forecast (table p hp V) (direct A hr) I O (D * Real.exp (-(c*H))) := by
  intro f hF hf
  have hw : Local (window H u) f := fun x y he => hF x y fun i hz => he i (hi hz)
  obtain ⟨r',hr',he⟩ := crown hp hh ha hH hr hw hf
  refine ⟨r',hr',fun g hG hg h hh' => ?_⟩
  let F := fun x => g x * h (project hr x)
  have h₁ : Local (V \ window (H/2) u) F := by
    intro x y hx
    have hy : project hr x = project hr y := by
      funext i
      refine hx ⟨_,hr i.property⟩ (mem_sdiff.mpr ⟨hr i.property,?_⟩)
      intro hi'
      apply ((Survey.ring_mem _ _ _).mp i.property).2
      rw [sub_eq_neg_add]
      exact window_iff.mp hi'
    simp only [F,hy,hG x y fun i h' => hx i (ho h')]
  have h₂ : UnitTest F := hg.mul (fun _ => hh' _)
  have hz := he F h₁ h₂
  simp only [F,mul_left_comm (f _) (g _),mul_left_comm (r' _) (g _)] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
