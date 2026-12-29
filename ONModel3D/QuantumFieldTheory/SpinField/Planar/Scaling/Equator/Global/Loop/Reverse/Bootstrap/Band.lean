module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two straight tests with the same radial budget

The first frame has relative height four times the nominal one, the
second fifteen times. Both fit within the original history radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump
open Arm.Slot.Step.Jump.Flat (broad relay)

variable {S : Finset Sweep.Site → ℝ} {C D r : ℝ} {v : ℝ → ℝ}

private theorem root_price (F : Frame) (ht : Test F) (x : ℝ) :
    √((broad F).e / (broad F).R) + √((relay F x).e / (relay F x).R) ≤
      6 * √(F.e / F.R) := by
  have hr := ht.width
  have he := ht.positive
  have h₁ : (broad F).e / (broad F).R = 4 * (F.e / F.R) := by
    simp only [broad]
    field_simp
  have h₂ : (relay F x).e / (relay F x).R = 15 * (F.e / F.R) := by
    simp only [relay]
    field_simp
    ring
  rw [h₁,h₂,sqrt_mul (by norm_num : (0:ℝ) ≤ 4),sqrt_mul (by norm_num : (0:ℝ) ≤ 15),
    ← add_mul]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [(sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩ : √(4:ℝ) ≤ 2),
      (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩ : √(15:ℝ) ≤ 4)]) (sqrt_nonneg _)

theorem Band.history (h : Band S C D v) (hs : Submodular S) (he : ExteriorMonotone S)
    (hc : 0 ≤ C) (hv : ∀ r > (0:ℝ), 0 ≤ v r) (hm : MonotoneOn v (Ioi 0)) :
    History S (6*C) (3*D) v := by
  intro r hr F hf hd hR
  obtain ⟨c,hc',hg⟩ := hf.graph
  have ht := hf.thin
  have hw := hf.width
  have hp := hf.positive
  have hu (E : Frame) (h₁ : 0 < E.R) (h₂ : 0 < E.e) (h₃ : E.e ≤ 5*E.R/2)
      (h₄ : D ≤ E.R) (h₅ : 8*E.R/5 ≤ r) :
      E.flatReading S ≤ C * (1+v r) * √(E.e/E.R) :=
    (h E h₁ h₂ h₃ h₄).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hm (show 0 < 8*E.R/5 by positivity) hr h₅)) hc) (sqrt_nonneg _))
  have h₁ := hu (broad F) (by change 0 < 5*F.R/4; positivity)
    (by change 0 < 5*F.e; positivity)
    (by change 5*F.e ≤ 5*(5*F.R/4)/2; linarith only [hw,ht])
    (by change D ≤ 5*F.R/4; linarith only [hd,hw])
    (by change 8*(5*F.R/4)/5 ≤ r; linarith only [hR])
  have h₂ := hu (relay F c) (by change 0 < F.R/3; positivity)
    (by change 0 < 5*F.e; positivity)
    (by change 5*F.e ≤ 5*(F.R/3)/2; linarith only [hw,ht])
    (by change D ≤ F.R/3; linarith only [hd])
    (by change 8*(F.R/3)/5 ≤ r; linarith only [hR,hr])
  refine (Flat.pair hs he hf hc' hg).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← mul_add]
  have hv' := hv r hr
  exact (mul_le_mul_of_nonneg_left (root_price F hf c) (by positivity :
    0 ≤ C * (1+v r))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
