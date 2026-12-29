module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Placement
import Mathlib.Tactic.Linarith

/-! The common growing buffer dominates the difference in the two orientations
until the last test enlargement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

variable {S : Finset Sweep.Site → ℝ} {r d w q t H : ℝ} {C D : Set ℂ}

def both (S : Finset Sweep.Site → ℝ) (t w h : ℝ) (C : Set ℂ) :=
  gain S (above t w h) C + gain S (below t w h) C

theorem half_turn (t r : ℝ) :
    (fun z => -(lineAt t).place z) ⁻¹' upper r =
      (lineAt t).place ⁻¹' Flat.bottom r r := by
  ext z
  simp only [upper,Flat.top,Flat.bottom,Flat.room,mem_preimage,mem_inter_iff,
    mem_ofPred_eq,Complex.neg_re,Complex.neg_im,abs_neg,neg_pos,neg_nonneg]
  grind

theorem both_eq (ht : TranslationInvariant S) (r t w h : ℝ) :
    both S t w h ((lineAt t).place ⁻¹' Flat.bottom r r) = G S r w h := by
  rw [both,pair_eq ht,above,below,gain_pull ht (lineAt t).rigid (Flat.window_bar ..)
    (Flat.window_bottom ..),← half_turn,gain_pull ht (lineAt t).rigid.negative
    (window_inner ..) (window_upper ..)]

theorem both_anti (hs : Submodular S) (t w h : ℝ) (hc : Sweep.Window C)
    (hd : Sweep.Window D) (hCD : C ⊆ D) : both S t w h D ≤ both S t w h C :=
  add_le_add (gain_anti hs (window_above ..) hc hd hCD)
    (gain_anti hs (window_below ..) hc hd hCD)

theorem bracket (hs : Submodular S) (he : ExteriorMonotone S) (ht : TranslationInvariant S)
    (p : Scale r d w q t H) {W : ℝ} (h₀ : w ≤ W) (h₁' : W ≤ 2*r)
    (hc : Sweep.Window (tray ((1-d)*r) ((1-d)*r) t H))
    (hd : Sweep.Window (tray (4*r) (4*r) t (H+5*r))) :
    G S r w (q*r) - G S (2*r) W (q*r) ≤
      both S t w (q*r) (tray ((1-d)*r) ((1-d)*r) t H) -
        both S t w (q*r) (tray (4*r) (4*r) t (H+5*r)) := by
  have hh : q*r ≤ 2*r := by linarith only [p.thin,p.half,p.radius]
  have h₁ := both_anti hs t w (q*r) hc
    (preimage_window (lineAt t).rigid (Flat.window_bottom ..)) p.start
  have h₂ := both_anti hs t w (q*r)
    (preimage_window (lineAt t).rigid (Flat.window_bottom ..)) hd p.finish
  rw [both_eq ht] at h₁ h₂
  exact sub_le_sub h₁ (h₂.trans (widen hs he h₀ h₁' hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
