module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Flip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Series.Bound

/-! Average over the two orientations of the second leaf before
comparing its contribution with a shared pair of layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

open NonGaussian.Bridge Sector
open Collision.Group (Payoff SummableAt mix mix_mono mix_add mix_swap mix_nonneg)

variable {I E : Type} [Fintype I] {v w : I → ℝ}

private theorem mix_symm_le {F G : Payoff I} (hw : 0 ≤ w)
    (hF : ∀ a b, 0 ≤ F a b) (hG : SummableAt w G)
    (h : ∀ a b, F a b + F b a ≤ G a b + G b a) : mix w F ≤ mix w G := by
  have hs : SummableAt w F := by
    refine (hG.add hG.swap).mono fun a b => ?_
    rw [abs_of_nonneg (hF a b)]
    exact (le_add_of_nonneg_right (hF b a)).trans (h a b)
  have hh := mix_mono hw (hs.add hs.swap) (hG.add hG.swap) h
  rw [mix_add hs hs.swap, mix_add hG hG.swap, mix_swap w F, mix_swap w G] at hh
  linarith only [hh]

/-- Compare two successive vertical sums by pairing the two orientations
  of the inner sum. -/
theorem mixed_le {F G : (I → ℕ) → (I → ℕ) → Payoff I} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hF : ∀ c d a b, 0 ≤ F c d a b) (hG : ∀ c d a b, |G c d a b| ≤ 1)
    (h : ∀ c d a b, F c d a b + F c d b a ≤ G c d a b + G c d b a) :
    mix v (fun c d => mix w (F c d)) ≤ mix v (fun c d => mix w (G c d)) := by
  have h0 (c d) := mix_nonneg hw (hF c d)
  have hs (c d) := SummableAt.of_bounded w (hG c d)
  have ht (c d) := mix_symm_le hw (hF c d) (hs c d) (h c d)
  have hsg : SummableAt v (fun c d => mix w (G c d)) := by
    refine SummableAt.of_bounded v (C := mix w (fun _ _ => 1)) fun c d => ?_
    rw [abs_of_nonneg ((h0 c d).trans (ht c d))]
    exact mix_mono hw (hs c d) (SummableAt.const w 1) fun a b =>
      (le_abs_self _).trans (hG c d a b)
  refine mix_mono hv (hsg.mono ?_) hsg ht
  intro c d
  rw [abs_of_nonneg (h0 c d)]
  exact ht c d

variable [Fintype E] (g : Graph I E)

private theorem paired (c d a b : I → ℕ) :
    residual g 1 (c+a) (d+b) * residual g 1 c d * residual g 1 a b +
    residual g 1 (c+b) (d+a) * residual g 1 c d * residual g 1 b a ≤
    Group.Pair.joint g c d c d a b + Group.Pair.joint g c d c d b a := by
  let X := residual g 1 (c+a) (d+b)
  let Y := residual g 1 (c+b) (d+a)
  rw [residual_comm g 1 b a, ← add_mul, ← add_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (Group.both g c d a b)
    (add_nonneg (residual_nonneg ..) (residual_nonneg ..))).trans ?_
  change (X + Y) * ((X + Y) / 2) ≤ X * X + Y * Y
  linarith only [sq_nonneg (X - Y)]

/-- Joining both leaves into a single layer dominates the three-factor
series, with the field on each edge kept at its original strength. -/
theorem mass_mix_le (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    mix v (fun c d => mix w (fun a b =>
      residual g 1 (c+a) (d+b) * residual g 1 c d * residual g 1 a b)) ≤
      mix v (fun c d => mix w (Group.Pair.joint g c d c d)) :=
  mixed_le hv hw (fun _ _ _ _ =>
    mul_nonneg (mul_nonneg (residual_nonneg ..) (residual_nonneg ..)) (residual_nonneg ..))
    (fun c d => abs_joint_le_one g c d c d) (paired g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
