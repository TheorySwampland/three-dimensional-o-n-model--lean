module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Representative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Compare two marked nonlinear terms before passing to the quotient. Only the base arguments need a small representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Filter Finset MeasureTheory NonGaussian Reference
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean zeroMean_decays zeroMean_sum zeroMean_mean)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open Actual.Update.Ring (Step input)
open Actual.Update.Power (Form extract weightCost secantCost)
open Actual.Overlap (Stable)
open Actual.Physical (Centered)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ e b B C c t D E : ℝ} {m d k : ℕ}
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {H G U V : Layers A}

open Actual.Residual (Rep)
open Actual.Update.Ring (input_pos input_two input_le)

def demand (d k : ℕ) := max (input d (2*k)) (input d 2)

theorem demand_two (d k : ℕ) : 2 ≤ demand d k :=
  ((input_two d (by decide : 0 < 2)).trans (Update.Ring.input_le _ _)).trans (le_max_right ..)

variable [Nonempty A]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem compare (hr : Stable ν η) (hp : Screen ν η) (hs : Step ν hc q z η)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hδ : 0 < δ) (hc' : 0 < c) (hC : 0 < C)
    (h : Estimate hc hq z d (2*k) δ c C)
    (ht : 0 < t) (ht' : t ≤ 1) (hE : 0 < E) (hE' : E ≤ 1)
    (hH : Decays q (demand d k) δ t H) (hG : Decays q (demand d k) δ t G)
    (hU : Decays q (demand d k) δ 1 U) (hV : Decays q (demand d k) δ 1 V)
    (hm : Decays q (demand d k) δ E (U-V))
    (hb : 0 < b) (hl : Rep hs.homogeneous (demand d k) δ (t*E) b B
      (summed q H - summed q G)) :
    Source.Bound z k c ((C+factor d C)*t*E)
      (summed z (forward hc hq z d H U) - summed z (forward hc hq z d G V)) := by
  obtain ⟨W,hW,hw⟩ := hl
  have h₂ := demand_two d k
  have hi : input d (2*k) ≤ demand d k := le_max_left ..
  have hj : input d 2 ≤ demand d k := le_max_right ..
  have h₃ : 0 < t*E := mul_pos ht hE
  have h₄ : t*E ≤ 1 := (mul_le_of_le_one_left hE.le ht').trans hE'
  have hG' := hG.mono le_rfl le_rfl ht'
  have hW' := hW.mono (by omega : demand d k ≤ 2*demand d k) le_rfl le_rfl
  have hL := Residual.sum_layers (one_le_two.trans h₂) hG' (hW'.mono le_rfl le_rfl h₄)
  have h₅ : summed z (forward hc hq z d H V) = summed z (forward hc hq z d (G+W) V) := by
    refine mixed hr hp hs hq hz hδ (by norm_num : (0:ℝ) < 1+1)
      (hH.mono hj le_rfl (ht'.trans (by norm_num))) (hL.mono hj le_rfl le_rfl)
      (hV.mono hj le_rfl (by norm_num)) hb (B := B) ?_
    rw [Residual.summed_add (le_refl 1) hδ (hG.mono h₂ le_rfl le_rfl)
      (hW'.mono h₂ le_rfl le_rfl),sub_add_eq_sub_sub]
    exact hw.mono (by omega) le_rfl le_rfl
  have h₆ := h.second hC hd ht ht' hE (hH.mono hi le_rfl le_rfl) (hm.mono hi le_rfl le_rfl)
  have h₇ := h.first (by omega) hC (hG'.mono hi le_rfl le_rfl) (hV.mono hi le_rfl le_rfl)
    h₃ h₄ (hW'.mono hi le_rfl le_rfl)
  have h₈ {L P : Layers A} (hL : Decays q (demand d k) δ (1+1) L)
      (hP : Decays q (demand d k) δ 1 P) :
      Decays z 2 c (C*(1+1)^(d+1)) (forward hc hq z d L P) :=
    (h (by norm_num : (0:ℝ) < 1+1) (hL.mono hi le_rfl le_rfl)
      (hP.mono hi le_rfl (by norm_num))).mono (by omega) le_rfl le_rfl
  have h₉ := hH.mono le_rfl le_rfl (ht'.trans (show (1:ℝ) ≤ 1+1 by norm_num))
  refine ⟨_,(Residual.sum_layers (by omega : 1 ≤ 2*k) h₆ h₇).mono le_rfl le_rfl
    (le_of_eq (by ring)),?_⟩
  rw [Residual.summed_add hk hc' h₆ h₇,forward_sub,
    Overlap.summed_difference hc' (h₈ h₉ hU) (h₈ h₉ hV),
    Overlap.summed_difference hc' (h₈ hL hV) (h₈ (hG'.mono le_rfl le_rfl (by norm_num)) hV),
    h₅]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
