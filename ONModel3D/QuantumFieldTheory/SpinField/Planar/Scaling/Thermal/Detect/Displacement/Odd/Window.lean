module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Extension
import Mathlib.Tactic.Linarith

/-! Induction over the radii with the bounded estimate available only up
to a largest radius S. It is enough to treat pairs of radii whose
difference is at most S, since at larger radii the initial bound applies. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Critical MeasureTheory

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Parity}
    {C A q K : ℝ} {d b R r s S : ℕ}

theorem induct_window (hν : Row β ν) (hA : 0 < A) (hq : 0 ≤ q) (hC : 0 < C)
    (hc : ∀ r : ℕ, 0 < r → Price β r C)
    (hB : ∀ r s : ℕ, R ≤ r → 0 < r → r ≤ S → b*r ≤ s → s ≤ 2*S →
      Earlier β ν A q R r s P → SupBound ν K q r s P)
    (hd : Small q C d) (hb : 8 * width d ≤ b)
    (ht : 4 * (3 * rate * width d) * (3:ℝ)^q ≤ b) (hK : 4*K*count d^2 ≤ A)
    (hnear : Real.sqrt (2*C) * (b:ℝ)^q ≤ A) (hR : R ≤ r)
    (hr : 0 < r) (hs : r ≤ s) (hS : s - r ≤ S) : Control β ν A q r s P := by
  suffices aux : ∀ m r s : ℕ, s-r = m → m ≤ S → R ≤ r → 0 < r → r ≤ s →
      Control β ν A q r s P from aux _ _ _ rfl hS hR hr hs
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r s hm hS hR hr hs
    rcases le_total s (b*r) with hl | hl
    · intro X M hX hM h₆
      exact (initial hν hC (hc _ hr) hr hX hM h₆ s).trans
        (base_le hq hM.le hnear (hr.trans_le hs) hl)
    have hw := width_ge d
    have h₁ : 2*r ≤ width d*r := Nat.mul_le_mul_right r hw
    have h₂ : 8*(width d*r) ≤ s := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right r hb).trans hl
    have he : Earlier β ν A q R r s P := by
      intro t l hRt ht htl hlt
      exact ih (l-t) (hlt.trans_eq hm) t l rfl (by omega) hRt ht htl
    refine upgrade_local hν hA hq hC (hc _ hr) hr
      (hB r s hR hr (by omega) hl (by omega) he) hd hb ht hK hl ?_ ?_
    · exact ih (s/2-r) (by omega) _ _ rfl (by omega) hR hr (by omega)
    · exact ih (s-width d*r) (by omega) _ _ rfl (by omega) (by omega) (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd
end
