module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Endpoints

/-! Rotate the opposite terminal and discard both internal
bond weights without changing the rotation estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ}
    {W : (V → Circle) → ℝ}

theorem Rotates.swap (hor : Rotates S T (graphWeight x y J) L) (hd : Disjoint S T) :
    Rotates T S (graphWeight x y J) L := by
  intro a b z
  rw [even_swap hd.symm,even_swap hd.symm]
  have he : spin z (spin z⁻¹ a) = a := by funext i; simp [spin]
  have h := even_spin S T x y J z b (spin z⁻¹ a)
  rw [he] at h
  exact h.trans_le (hor b a z⁻¹)

omit [Fintype V] [Fintype E] in
theorem outside_union (hs : Separate S T x y J) :
    outside T x y (outside S x y J) = outside (S ∪ T) x y J := by
  funext e
  by_cases h : J e = 0
  · simp [outside,h]
  rcases hs e h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [outside,h₁,h₂]

theorem Rotates.both (hor : Rotates S T (graphWeight x y J) L)
    (hd : Disjoint S T) (hs : Separate S T x y J) :
    Rotates S T (graphWeight x y (Stress.Fixed.Gap.Arm.Uncolored.outside (S ∪ T) x y J)) L := by
  rw [← outside_union hs]
  exact (hor.outside.swap hd).outside.swap hd.symm

theorem Rotates.change (hor : Rotates S T (graphWeight x y J) L)
    (hL : 0 ≤ L) (a b : V → Circle) (z : Circle) :
    let W := graphWeight x y J
    |even S T W a b - even S T W a (spin z b)| ≤ (Real.exp L - 1) * even S T W a b := by
  intro W
  have h₀ := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hL)
  have h₁ : even S T W a (spin z b) ≤ Real.exp L * even S T W a b := hor a b z
  have h₂ : even S T W a b ≤ Real.exp L * even S T W a (spin z b) := by
    simpa only [spin,inv_mul_cancel_left] using hor a (spin z b) z⁻¹
  rw [abs_sub_le_iff]
  constructor
  · rcases le_total (even S T W a (spin z b)) (even S T W a b) with h|h
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left h h₀)
      rw [sub_mul,one_mul]
      exact sub_le_sub h₂ le_rfl
    exact (sub_nonpos.mpr h).trans (mul_nonneg h₀ (even_pos _ _ _ _ _ _ _).le)
  rw [sub_mul,one_mul]
  exact sub_le_sub h₁ le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
