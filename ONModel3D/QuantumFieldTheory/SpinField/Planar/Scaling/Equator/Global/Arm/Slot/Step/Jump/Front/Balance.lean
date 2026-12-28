module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Recenter
import Mathlib.Tactic.Linarith

/-! # Exact deduction of the two straight ends

Two half-radius end readings and the widened central reading
sum to the full strip rate. The identity holds separately for each
moving level and each orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

open Shoulder.Corner (front_integral integrable_front)

def ends (S : Finset Sweep.Site → ℝ) (R : ℝ) (f : ℝ → ℝ) :=
  (∫ y in Ioo 0 (R/2), edgeRead S R f y) +
    ∫ y in Ioo (7*R/2) (4*R), edgeRead S R f y

private theorem join {f : ℝ → ℝ} {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w)
    (hi : IntegrableOn f (Ioo u w)) :
    (∫ y in Ioo u v, f y) + (∫ y in Ioo v w, f y) = ∫ y in Ioo u w, f y := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu).mpr
    (hi.mono_set (Ioo_subset_Ioo_right hv))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hv).mpr
    (hi.mono_set (Ioo_subset_Ioo_left hu))
  simp only [setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [← intervalIntegral.integral_of_le hu,← intervalIntegral.integral_of_le hv,
    ← intervalIntegral.integral_of_le (hu.trans hv)]
  exact intervalIntegral.integral_add_adjacent_intervals h₁ h₂

theorem balance (hs : StripEntropy S b) (hR : 0 < R) (hg : Simple R e g) (t : ℝ) :
    total S R g t (3*R/2) + ends S R (profile R g t) = stripRate S (4*R) := by
  have hm := measurable_profile R hg.measurable t
  have hi : IntegrableOn (edgeRead S R (profile R g t)) (Ioo 0 (4*R)) :=
    integrable_front hs.site _ hm
  have hh : ∃ B : ℝ, ∀ y ∈ Ioo 0 (4*R), |profile R g t y| ≤ B := by
    refine ⟨4*e+|t|,fun y _ => ?_⟩
    rw [profile,abs_neg,translate]
    refine (abs_sub _ _).trans (add_le_add (hg.bound _) ?_)
    split
    · exact le_rfl
    exact abs_zero.le.trans (abs_nonneg _)
  have h₁ : R/2 ≤ 7*R/2 := by linarith only [hR]
  have h₂ : 7*R/2 ≤ 4*R := by linarith only [hR]
  rw [centered S hR,ends,← add_assoc,add_comm _ (∫ y in Ioo 0 (R/2), _),
    join (half_pos hR).le h₁ (hi.mono_set (Ioo_subset_Ioo_right h₂)),
    join ((half_pos hR).le.trans h₁) h₂ hi]
  exact front_integral hs (by positivity) hm hh (untied hg t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end
