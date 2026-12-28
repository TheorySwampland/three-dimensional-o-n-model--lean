module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Leg.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Depth and side bounds for the tangential panels -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Leg

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}

open Step.Jump
variable {s t : ℝ}

theorem below (hr : 0 < r) (hs : 0 < s) (hz : z ∈ (panel r s).lower) :
    z.im < r ∧ (z.re < 5*s*r → z.im < r-64*s^2*r) ∧
      (3*s*r < z.re → z.re < 5*s*r → z.im ≤ r-1024*s^2*r) := by
  have he : z.im-r < (panel r s).graph ((panel r s).x z) := hz.1.2
  have hh := (level r s hr z).2
  have h₀ : 3*s*r < z.re → z.re < 5*s*r → z.im ≤ r-1024*s^2*r := by
    intro h₁ h₂
    by_contra! h
    apply hz.2
    refine ⟨hz.1.1,(strip ..).mpr ⟨h₁,h₂⟩,?_⟩
    change |z.im-r-(panel r s).graph ((panel r s).x z)| < 1024*s^2*r
    rw [abs_of_neg (sub_neg.mpr he)]
    linarith only [h,hh]
  refine ⟨by linarith only [he,hh],?_,h₀⟩
  intro h₁
  rcases le_or_gt z.re (3*s*r) with h₂|h₂
  · rw [low_level h₂ hs hr] at he
    linarith only [he]
  linarith only [h₀ h₂ h₁,mul_pos (sq_pos_of_pos hs) hr]

theorem upper (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (hz : z ∈ (panel r s).upper) (hy : z.im < r) :
    z.re ≤ 3*s*r ∧ r-64*s^2*r ≤ z.im := by
  have he : (panel r s).graph ((panel r s).x z) ≤ z.im-r := hz.1.2
  have hh := (level r s hr z).1
  refine ⟨?_,by linarith only [he,hh]⟩
  by_contra! h
  rcases lt_or_ge z.re (5*s*r) with h₁|h₁
  · apply hz.2
    refine band hr hs hu h h₁ ?_
    rw [abs_of_neg (sub_neg.mpr hy)]
    linarith only [he,hh,mul_pos (sq_pos_of_pos hs) hr]
  rw [high_level h₁ hs hr] at he
  exact (sub_neg.mpr hy).not_ge he

theorem inside (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (hz : z ∈ (panel r s).zone) (hy : z.im < r - 64*s^2*r) : ‖z‖ < r := by
  obtain ⟨h₁,h₂,h₃⟩ := (zone ..).mp hz
  have hp := mul_pos hs hr
  have h₀ : 0 < z.im := by
    linarith only [(abs_lt.mp h₃).1,mul_le_mul_of_nonneg_right hu hr.le,hr]
  have hx := sq_lt_sq' (by linarith only [h₁,hp] : -(6*s*r) < z.re) h₂
  have hh := mul_lt_mul_of_pos_right hy hr
  apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hv : z.im < r := by linarith only [hy,mul_pos (sq_pos_of_pos hs) hr]
  linarith only [hx,hh,sq_nonneg (s*r),mul_lt_mul_of_pos_left hv h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Leg
end
