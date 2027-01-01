module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Speed
import Mathlib.Tactic.Linarith

/-! One support circle and one radial reading for each side of the
marker pair. The curvature is independent of the final chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Real Biarc
open Bow.Fan (Chart Steady Wide radialSize)
open Latitude (widths)
open Portal (pitch Tight above)
open Pencil (Band depth)
open scoped RealInnerProductSpace

variable {a u v r s j θ : ℝ}
    {g : Chart} {ε : ℝ} {t m : ℝ → ℝ}

open Strong.Hinge (arc)

theorem support (ha : a ∈ Ioc 0 (1/10^40:ℝ)) (hj : |j| = a) (he : |ε| ≤ 1)
    (hw : Wide θ g) (hr : ∀ r ∈ widths, |radialSize θ g r-r| ≤ 1/1000)
    (ht : Tight (ε*a) (fun r => t r-pitch a (radialSize θ g r))) (hm : Tight (ε*a) m) :
    ∃ κ : ℝ → ℝ, Ready (10^8) κ ∧ ∀ r : ℝ, ∀ R : Portal.Rigid,
      ∃ f : Biarc.Frame, f.base = R (triple √(1-a^2) j 0) ∧
        ∀ z : ℂ, z ∈ arc f (κ r) ↔ above a (t r) (m r) j (R.symm (stereo z)) := by
  have hp : Pencil.Small a := ⟨ha.1,by linarith only [ha.2]⟩
  have hh : ε*a ≤ 1/10^8 := by
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp he).2 ha.1.le,ha.2]
  have h₁ (r) (h : r ∈ widths) : Band (radialSize θ g r) :=
    ⟨by linarith only [h.1,(abs_le.mp (hr r h)).1],
      by linarith only [h.2,(abs_le.mp (hr r h)).2]⟩
  have h₂ (r) (h : r ∈ widths) : |t r| ≤ 4 := by
    have hc : pitch a (radialSize θ g r) ∈ Icc 1 3 := hp.slope_bounds (h₁ r h)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (ht.1 r h),hh,hc.1,hc.2]
  have h₃ (r) (h : r ∈ widths) : |m r| ≤ 1 := (hm.1 r h).trans (by linarith only [hh])
  refine ⟨fun r => curvature (Pencil.level a) j (t r) (m r),
    ⟨continuous hp hw h₁ ht hm,?_⟩,fun r => frame hp hj (t r) (m r)⟩
  intro r h
  have hk := (range hp.level_bounds (by rw [hj]; linarith only [hp.2] : |j| ≤ 1/100)
    (h₂ r h) (h₃ r h)).2
  refine ⟨abs_le.mp (hk.trans (by norm_num : (6:ℝ) ≤ 11)),?_⟩
  intro s hs
  rcases lt_trichotomy r s with hl | rfl | hl
  · exact speed hp hj hh hw h₁ ht hm h₂ h₃ h hs hl
  · simp
  · rw [abs_sub_comm,abs_sub_comm (curvature ..)]
    exact speed hp hj hh hw h₁ ht hm h₂ h₃ hs h hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
