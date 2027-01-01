module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Axis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the approximate measured panels and periodic Gaussian
tests directly. The resulting dichotomy refers only to the
physical rapidity orbit and its twist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Real Set

variable {k m : ℕ} {d l e c K : ℝ} {a : ℝ → ℂ}

theorem realize (hk : 0 < k) (hw : Fan.width k 0 ≤ 1) (hc : c ∈ Ioc (0:ℝ) (1/16))
    (he : 0 < e) (hK : 0 < K)
    (h : ∀ s : ℝ, 0 < |s| → ∀ N : ℕ, 1 ≤ N → Fan.Height k N c |s|⁻¹ →
      Approximate a s k N (Sheet.breadth k) (Sheet.orientation s) d l e
        (K * loss |s|⁻¹ m)) :
    Windows a d (Fan.factor d l) := by
  have hL := Sheet.breadth_nonneg k
  refine windows (m := m) hk hc he (mul_nonneg zero_le_two (nonneg hL d hK.le)) ?_
  intro s hs N hn hu
  have hp : 0 < K * loss |s|⁻¹ m := by unfold loss; positivity
  obtain ⟨v,hv⟩ := (h s hs N hn hu).read (Sheet.orientation_abs s) hk hw hL hp
  refine ⟨v,?_⟩
  rwa [show 2 * constant (Sheet.breadth k) d K * loss |s|⁻¹ m =
      2 * constant (Sheet.breadth k) d (K * loss |s|⁻¹ m) by unfold constant; ring]

theorem result (hk : 0 < k) (hw : Fan.width k 0 ≤ 1) (hc : c ∈ Ioc (0:ℝ) (1/16))
    (he : 0 < e) (hK : 0 < K) (hd : 0 < d) (hl : 1 ≤ d-l)
    (ha : Continuous a ∧ ∀ n : ℕ, 0 < n →
      Function.Periodic (test a n) ((2:ℂ)*π*Complex.I))
    (h : ∀ s : ℝ, 0 < |s| → ∀ N : ℕ, 1 ≤ N → Fan.Height k N c |s|⁻¹ →
      Approximate a s k N (Sheet.breadth k) (Sheet.orientation s) d l e
        (K * loss |s|⁻¹ m)) :
    (∀ t, a t = a 0) ∧ (1 < d-l → ∀ t, a t = 0) := by
  have ht := classify_periodic ha hd (Fan.factor_le hl) (realize hk hw hc he hK h)
  exact ⟨ht.1,fun hi => ht.2 (Fan.factor_lt hi)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
