module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Graph.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Center.Advance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The end of a slit in the conditioning disk is a test in a regular
frame. The frame depends on the distance to the retained wings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot

namespace Slit

open Arm.Opening Arm.Buffer

variable {r l s p e : ℝ} {z : ℂ}

theorem frame (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/2) :
    Shoulder.Frame .curved 10000 (1/2048) ⟨0,r⟩ (l*r/128) (l*r/2) (Graph.arc r) := by
  have hp := mul_pos hl hr
  have hh := mul_le_mul_of_nonneg_right hu hr.le
  have h₁ : 0 < l*r/2 := half_pos hp
  have h₂ : l*r/2 ≤ r := by linarith only [hr,hh]
  refine ⟨h₁,by linarith only [hp],by linarith only [hp],?_,
    Graph.arc_regular hr h₁ h₂ ?_,Graph.arc_regular hr h₁ h₂ ?_⟩
  · intro x hx
    change |x-0| ≤ _ at hx
    rw [sub_zero] at hx
    have hi := Graph.arc_lip hr
      (show |x| ≤ 99*r/100 by linarith only [hr,hh,hx])
      (show |(0:ℝ)| ≤ 99*r/100 by rw [abs_zero]; positivity)
    have he : Graph.arc r 0 = r := by
      simp [Graph.arc,Real.sqrt_sq hr.le]
    rw [he,sub_zero] at hi
    change |Graph.arc r x - r| ≤ l*r/2
    linarith only [hi,hx,hp]
  all_goals
    intro u ha
    simp only [mem_Icc] at ha
    exact abs_le.mpr ⟨by linarith only [ha.1,hh,hr,hp],by linarith only [ha.2,hh,hr,hp]⟩

theorem inside (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/2)
    (hz : z ∈ Shoulder.box ⟨0,r⟩ (l*r/128) (2*(l*r/2))) :
    0 < z.im ∧ z ∈ strip (2*r) (-(l*r)) (l*r) := by
  have hp := mul_pos hl hr
  have hh := mul_le_mul_of_nonneg_right hu hr.le
  change |z.re-0| < l*r/128 ∧ |z.im-r| < 2*(l*r/2) at hz
  rw [sub_zero] at hz
  obtain ⟨hy,hy'⟩ := abs_lt.mp hz.2
  have h₀ : 0 < z.im := by linarith only [hy,hh,hr]
  exact ⟨h₀,by rw [abs_of_pos h₀]; linarith only [hy',hh,hr],
    abs_lt.mp (by linarith only [hz.1,hp])⟩

theorem lower (hr : 0 < r) (hy : 0 < z.im) :
    z ∈ D r ↔ z.im < Graph.arc r z.re := by
  rw [Arm.Opening.disk,← sq_lt_sq₀ (norm_nonneg _) hr.le,Complex.sq_norm,
    Complex.normSq_apply,Graph.arc,Real.lt_sqrt hy.le]
  constructor <;> intro h <;> linarith only [h]

theorem test (hr : 0 < r) (hl : 0 < l) (hs : 0 < s) (hu : s ≤ 1/65536)
    (h₁ : s ≤ l/1024) (h₂ : s ≤ p*l) (e : ℝ) :
    Shoulder.Test (1/2048) p ⟨0,r⟩ (l*r/128) (l*r/2) (Graph.arc r)
      (top r (s^2/4) e) := by
  refine ⟨window_top ..,?_⟩
  intro z hz
  have hy : 0 < z.im := hz.2
  have hx := Center.end_range hr hs hu hz.1.2
  have h₀ : r-s^2/4*r < |z.im| := hz.1.2.2
  rw [abs_of_pos hy] at h₀
  constructor
  · change |z.re-0| ≤ l*r/128 - 2*(1/2048)*(l*r/2)
    rw [sub_zero]
    linarith only [hx,mul_le_mul_of_nonneg_right h₁ hr.le,mul_pos hl hr]
  rw [abs_of_neg (sub_neg.mpr ((lower hr hy).mp hz.1.2.1))]
  have h₃ : Graph.arc r z.re ≤ r :=
    (Real.sqrt_le_iff).mpr ⟨hr.le,sub_le_self _ (sq_nonneg _)⟩
  linarith only [h₀,h₃,mul_le_mul_of_nonneg_right h₂ hr.le,
    mul_le_mul_of_nonneg_right hu (mul_pos hs hr).le,mul_pos hs hr]

end Slit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
