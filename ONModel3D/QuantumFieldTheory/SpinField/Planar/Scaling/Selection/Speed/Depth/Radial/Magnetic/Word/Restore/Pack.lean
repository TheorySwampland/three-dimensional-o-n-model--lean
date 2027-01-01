module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Group

/-! Unpack a prediction on grouped words. Each daughter's support is transferred to its unique parent. -/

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

def unpacked (m : ℕ) (M : Report (LettersOn (Word A m) V) Y) :
    Report (LettersOn A (region 0 m V)) Y :=
  fun h x => M h (pack m V x)

omit [Fintype A] in
theorem local_packed {f : LettersOn A (region 0 m V) → ℝ} (h : Local I f) :
    Local (I.image (index 0 m)) (f ∘ (pack m V).symm) := by
  intro x y he
  refine h _ _ fun i hi => ?_
  let j := (Chain.Scale.Report.Gain.Trace.address m V).symm i
  exact congrFun (he j.1 (mem_image_of_mem _ hi)) j.2

variable [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {q : Letters (Word A m)} {M : Report (LettersOn (Word A m) V) Y}

theorem unpack_forecast (hp : Strict p) (hq : Packed p q)
    (h : Forecast (table q (hq.strict hp) V) M (I.image (index 0 m)) (O.image (index 0 m)) E) :
    Forecast (table p hp (region 0 m V)) (unpacked m M) I O E := by
  intro f hF hf
  obtain ⟨r',hr,he⟩ := h _ (local_packed hF) (fun _ => hf _)
  refine ⟨r',hr,fun g hG hg u hu => ?_⟩
  have hx := he _ (local_packed hG) (fun _ => hg _) u hu
  simp only [Law.mean,table] at hx ⊢
  rw [← hq.sum,← hq.sum] at hx
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at hx
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
