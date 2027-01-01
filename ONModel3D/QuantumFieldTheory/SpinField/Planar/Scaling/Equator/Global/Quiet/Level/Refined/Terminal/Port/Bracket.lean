module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The union and intersection tests for a short sweep agree with their endpoint tests off the two terminal patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

theorem bracket (hw : w ∈ tiny) (hx : ‖x‖ = 1) (hd : 0 ≤ sin d)
    (hu : u ∈ Icc 0 w) (hv : v ∈ Icc (s-u) (s+u)) (hn : ¬Shade d s r w x) :
    (cos r < altitude d v x → cos r < altitude d (s+u) x ∨ cos r < altitude d (s-u) x) ∧
    (cos r < altitude d (s+u) x ∧ cos r < altitude d (s-u) x → cos r < altitude d v x) := by
  have hm : |v-s| ≤ w := abs_le.mpr (by constructor <;>
    linarith only [hv.1,hv.2,hu.2])
  have ha : |u| ≤ w := (abs_of_nonneg hu.1).trans_le hu.2
  have hb : |-u| ≤ w := (abs_neg u).trans_le ha
  have h₁ := rising (s := s) hw hb hm (by linarith only [hv.1]) hx hd
  have h₂ := rising (s := s) hw hm ha (by linarith only [hv.2]) hx hd
  rw [show s+(v-s)=v by ring,← sub_eq_add_neg] at h₁
  rw [show s+(v-s)=v by ring] at h₂
  by_cases ht : |northward s x| ≤ 4*w
  · have he (a : ℝ) (hi : |a| ≤ w) :
        |altitude d (s+a) x-altitude d s x| ≤ 6*w^2 := by
      linarith only [(Span.same hi d).compare hx s,mul_le_mul_of_nonneg_left ht hw.1.le]
    have hc := he _ hm
    rw [show s+(v-s)=v by ring] at hc
    have hf := he _ ha
    have hn' : ¬ |altitude d s x-cos r| ≤ 10*w^2 := fun h => hn ⟨h,ht⟩
    rw [not_le,lt_abs] at hn'
    rw [abs_le] at hc hf
    constructor
    · intro h
      left
      rcases hn' with h'|h' <;> linarith only [h',h,hc.2,hf.1,sq_nonneg w]
    intro h
    rcases hn' with h'|h' <;> linarith only [h',h.1,hc.1,hf.2,sq_nonneg w]
  rw [not_le,lt_abs] at ht
  rcases ht with ht|ht
  · have hp : 2*w ≤ northward s x := by linarith only [ht,hw.1]
    exact ⟨fun h => .inl (h.trans_le (h₂.1 hp)),fun h => h.2.trans_le (h₁.1 hp)⟩
  have hp : northward s x ≤ -(2*w) := by linarith only [ht,hw.1]
  exact ⟨fun h => .inr (h.trans_le (h₁.2 hp)),fun h => h.1.trans_le (h₂.2 hp)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
