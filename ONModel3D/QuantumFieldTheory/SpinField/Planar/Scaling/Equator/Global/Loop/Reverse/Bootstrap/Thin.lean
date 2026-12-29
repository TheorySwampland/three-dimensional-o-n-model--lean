module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Band
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction to thin straight bands

It suffices to test the straight price below an aspect ratio of one
thousandth. The two height increments use only such bands if the
original step is fifteen times thinner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump
open Arm.Slot.Step.Jump.Flat (broad relay)

variable {S : Finset Sweep.Site → ℝ} {C D r : ℝ} {v : ℝ → ℝ}

def Thin (S : Finset Sweep.Site → ℝ) (C D : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ E : Frame, 0 < E.R → 0 < E.e → E.e/E.R ≤ 1/1000 → D ≤ E.R →
    E.flatReading S ≤ C * (1+v (8*E.R/5)) * √(E.e/E.R)

def Small (S : Finset Sweep.Site → ℝ) (C D : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ r > (0:ℝ), ∀ F : Frame, Test F → D ≤ F.R → F.R ≤ r/2 →
    F.e/F.R ≤ 1/15000 → F.reading S ≤ C*(1+v r) * √(F.e/F.R)

theorem History.small (h : History S C D v) : Small S C D v :=
  fun r hr F hf hd hR _ => h r hr F hf hd hR

theorem Thin.small (h : Thin S C D v) (hs : Submodular S) (he : ExteriorMonotone S)
    (hc : 0 ≤ C) (hv : ∀ r > (0:ℝ), 0 ≤ v r) (hm : MonotoneOn v (Ioi 0)) :
    Small S (8*C) (3*D) v := by
  intro r hr F hf hd hR ht
  obtain ⟨c,hc',hg⟩ := hf.graph
  have hw := hf.width
  have hp := hf.positive
  have hv' := hv r hr
  have hu (E : Frame) (h₁ : 0 < E.R) (h₂ : 0 < E.e) (h₃ : E.e/E.R ≤ 15*(F.e/F.R))
      (h₄ : D ≤ E.R) (h₅ : 8*E.R/5 ≤ r) :
      E.flatReading S ≤ C * (1+v r) * (4*√(F.e/F.R)) := by
    refine (h E h₁ h₂ (by linarith only [h₃,ht]) h₄).trans ?_
    apply mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hm (show 0 < 8*E.R/5 by positivity) hr h₅)) hc)
      _ (sqrt_nonneg _) (by positivity)
    rw [sqrt_le_iff]
    exact ⟨by positivity, by
      rw [mul_pow,sq_sqrt (by positivity)]
      linarith only [h₃,div_pos hp hw]⟩
  have h₁ := hu (broad F) (by change 0 < 5*F.R/4; positivity)
    (by change 0 < 5*F.e; positivity)
    (by simp only [broad]; field_simp; linarith only [hp])
    (by change D ≤ 5*F.R/4; linarith only [hd,hw])
    (by change 8*(5*F.R/4)/5 ≤ r; linarith only [hR])
  have h₂ := hu (relay F c) (by change 0 < F.R/3; positivity)
    (by change 0 < 5*F.e; positivity)
    (by simp only [relay]; field_simp; linarith only [hp])
    (by change D ≤ F.R/3; linarith only [hd])
    (by change 8*(F.R/3)/5 ≤ r; linarith only [hR,hr])
  exact (Flat.pair hs he hf hc' hg).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
