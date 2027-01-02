module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Escape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Heights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pass from nonexceptional heights to the full family of principal measurements. Only the common scalar price changes. Leaf and corner cancellations are untouched. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Filter Set Metric
open Twist
open scoped Topology
variable {k N m : ℕ} {c s d l e K L σ τ u : ℝ} {a : ℝ → ℂ}
    {S : Set ℝ}

theorem panel_mono {C C' : ℝ} {v : Book.Index k N → ℂ}
    (hk : 0 < k) (hw : Twist.Fan.width k 0 ≤ 1)
    (h : Log.Panel k N (Sheet.breadth k) σ d l e C v)
    (hs : |σ| = 1) (ht : |τ| = 1) (he : C ≤ C') :
    Log.Panel k N (Sheet.breadth k) τ d l e C' v := by
  have hb := Sheet.breadth_nonneg k
  have hp := Sheet.size_pos hb
  have hi (n : ℕ) (u u' : ℝ) (h₀ : u ≤ u') :
      Log.payment (Sheet.breadth k) σ d l (Twist.Fan.width k n) u ≤
        Log.payment (Sheet.breadth k) τ d l (Twist.Fan.width k n) u' := by
    rw [Log.pay hs hk hw hb,Log.pay ht hk hw hb,Log.constant,Log.constant]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₀ zero_le_two) (Real.rpow_nonneg hp.le _))
      (Real.rpow_nonneg (Twist.Fan.positive hk n).le _)
  refine ⟨h.cancel,fun j => (h.leaves j).trans (hi _ _ _ he),
    fun n j => (h.nodes n j).trans (hi _ _ _ ?_)⟩
  exact mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (Twist.Fan.relative_mem N n.val).1.le _)

theorem fill (hk : 0 < k) (hw : Twist.Fan.width k 0 ≤ 1)
    (hc : c ∈ Ioc (0:ℝ) (1/16)) (he : 0 < e) (hK : 0 < K)
    (ha : Continuous a) (h : S.Countable)
    (hu : ∀ t : ℝ, 0 < |t| → |t|⁻¹ ∉ S → ∀ N : ℕ, 1 ≤ N → Fan.Height k N c |t|⁻¹ →
      Log.Approximate a t k N (Sheet.breadth k) (-Sheet.orientation t) d l e
        (K*Log.loss |t|⁻¹ m)) :
    Log.Windows a d (Fan.factor d l) := by
  refine Log.realize (K := 2*K) (m := m) hk hw hc he (by positivity) ?_
  intro s hs N hn hd ε hε
  obtain ⟨t,ht,hS,hN,hL,hb⟩ := escape h ha hs hd m d (half_pos hε)
  obtain ⟨v,hv,hv'⟩ := hu t ht hS N hn hN _ (half_pos hε)
  refine ⟨v,panel_mono hk hw hv (by rw [abs_neg,Sheet.orientation_abs])
    (Sheet.orientation_abs _) ?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hL hK.le]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (change a d t) _).trans
    (by linarith only [hb,hv'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
