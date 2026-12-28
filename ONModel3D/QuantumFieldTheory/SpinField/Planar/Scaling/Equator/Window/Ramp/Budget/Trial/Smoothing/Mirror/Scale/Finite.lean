module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail
import Mathlib.Tactic.Linarith

/-! Choice of buffered recording cubes and outer wired cubes, with constants
uniform over all finite free volumes and all sizes of the observable family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian.Qualification (amplitude amplitude_pos)
open Plan.Scale (State Growth)
open Relay (tau FirstRate SecondRate)

variable {ν : State} {α A C H K M : ℝ}

theorem finite (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hK : 1 ≤ K) (hH : 0 ≤ H)
    (h₁ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → FirstRate ν o l d K)
    (h₂ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → SecondRate ν o l d H)
    (hR : RotationBound) (hM : 1 ≤ M) (hA : 1 ≤ A) (hw : Records ν M A) :
    ∃ k : ℕ, ∃ B : ℝ, 1 ≤ k ∧ 1 ≤ B ∧ Relay.Mirror.Finite ν k B := by
  obtain ⟨k,hk,hm⟩ := Tail.bound ht hM
  obtain ⟨j,hj⟩ := exists_nat_ge (C * (2*K)^2)
  have hp : 1 ≤ j := by
    have h : 1 ≤ C * (2*K)^2 :=
      one_le_mul_of_one_le_of_one_le a.constant
        (one_le_pow₀ (by linarith only [hK]))
    exact_mod_cast h.trans hj
  let B := A * (16 * H) * (C * (k:ℝ)^2)
  refine ⟨j*k,max 1 B,Nat.mul_pos hp (by omega),le_max_left _ _,?_⟩
  intro r d hr hd x hx Λ hΛ hΛ' ι _ X Y hX hy hs he hb
  rw [Nat.mul_assoc] at hd
  have hr' : r < k*r := by
    have := Nat.mul_le_mul_right r hk
    omega
  have hk' := hr.trans hr'.le
  have hl := (Nat.le_mul_of_pos_left (k*r) hp).trans hd
  have hd' := hk'.trans hl
  have h₀ := origin hΛ
  have hx' := gap hx
  have hx'' := hx'.trans_eq (Prediction.gap_symm 0 x)
  have hu := small a hj hk' hl hd (h₁ 0 _ d hk' hl)
  have hv := small a hj hk' hl hd (h₁ x _ d hk' hl)
  obtain ⟨hL,hL',hc⟩ := cost a (zero_le_one.trans hA) hH hr hr'.le le_rfl hl
    hu hv (h₂ 0 _ d hk' hl) (h₂ x _ d hk' hl)
  have hs₀ := Relay.cube_inside 0 hl
  have hs₁ := Relay.cube_inside x hl
  have hd₀ := apart hd' le_rfl hx'
  have hd₁ := apart hd' le_rfl hx''
  have ht₀ := hR _ _ _ _ Λ hs₀ hs₁ h₀ hΛ' hd₀ hd₁ hu hv
  have ht₁ := hR _ _ _ _ Λ hs₁ hs₀ hΛ' h₀ hd₁ hd₀ hv hu
  rw [mul_right_comm] at ht₁
  have h₀' := inside hl h₀
  have h₁' := inside hl hΛ'
  refine (hw r (k*r) x Λ hr hr' h₀' h₁' (apart hd' hl hx') (apart hd' hl hx'')
    (hm r 0 Λ hr h₀') (hm r x Λ hr h₁') _ hL hL' ht₀ ht₁ X Y hX hy hs he hb).trans
    (hc.trans ?_)
  exact mul_le_mul_of_nonneg_right (le_max_right 1 B)
    (div_pos (amplitude_pos a.free d) (amplitude_pos a.free r)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale
end
