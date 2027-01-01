module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Swap
import Mathlib.Tactic.Ring

/-! A weak prediction on the coarser table pulls back through the channel. The two exterior replacements use the same private kernel. -/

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

variable {A C Y : Type} [Fintype A] [Fintype C]
    {V I O W T : Finset Site} {E D : ℝ}
    {p : Law (LettersOn A V)} {K : A → Law C}
    {R S : Kernel (LettersOn C V) (LettersOn A V)}

def prior (K : A → Law C) (M : Report (LettersOn C V) Y) :
    Report (LettersOn A V) Y :=
  fun h x => (batch K x).mean (M h)

variable {M : Report (LettersOn C V) Y}

omit [Fintype A] in
theorem Contracts.prior (h : Contracts M) (K : A → Law C) :
    Contracts (Restore.prior K M) :=
  fun g hg _ => mean_bound _ (h g hg)

theorem pull (hR : Accurate p K R I O E) (hS : Accurate p K S O ∅ E)
    (hr : Local W R.mass) (hs : Local T S.mass) (hm : Contracts M)
    (hd : Forecast (p.bind (batch K)) M W T D) :
    Forecast p (prior K M) I O (D + 3*E) := by
  intro f hF hf
  have hr' := parent_unit R hf
  obtain ⟨r,hv,hv'⟩ := hd _ (parent_local hr f) hr'
  refine ⟨r,hv,fun g hG hg h hh => ?_⟩
  have h₁ := inner_swap hR hF hf hG hg (hm _ hh)
  have h₂ := outer_swap hS hG hg (hr'.mul (hm _ hh))
  have h₃ := hv' _ (parent_local hs g) (parent_unit S hg) h hh
  have h₄ := outer_swap hS hG hg (hm _ (hv.mul hh))
  rw [abs_sub_comm] at h₄
  have hx := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  have hy := (abs_sub_le _ _ _).trans (add_le_add h₃ h₄)
  exact ((abs_sub_le _ _ _).trans (add_le_add hx hy)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
