module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Ratio
public import Mathlib.Tactic.Linarith

/-!
# Arbitrary signed horizontal observations at the two ends

Compare the unmarked joint sum with the product of the two unmarked
marginal sums. The cost uses only the even angular variation and the
single-pin estimates, so any valid bound for these may be used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}

variable {a b : V → Circle} {δ : ℝ}

theorem signed (hd : Disjoint S T) (hs : Separate S T x y J) (hJ : 0 ≤ J)
    (hL : 0 ≤ L)
    (hor : ∀ a b : V → Circle, ∀ z : Circle, even S T (graphWeight x y J) a
      (fun i => z*b i) ≤ Real.exp L * even S T (graphWeight x y J) a b)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hps : Condition S T x y J L) (hpt : Condition T S x y J L)
    (hf : ∀ k ∈ S, f k ∈ S) (hg : ∀ k ∈ T, g k ∈ T) (a b : V → Circle) :
    let W := graphWeight x y J
    let Z := ∫ w, W w ∂XY.product V
    let U := graphWeight x y (outside (S ∪ T) x y J)
    let P := ∑ r, ∑ s, even S T U (orient f a r) (orient g b s)
    let X := ∑ r, pinned S (graphWeight x y (outside S x y J)) (orient f a r)
    let Y := ∑ s, pinned T (graphWeight x y (outside T x y J)) (orient g b s)
    P * Z ≤ Real.exp (10*L) * (X*Y) ∧ X*Y ≤ Real.exp (10*L) * (P*Z) := by
  intro W Z U P X Y
  have ha : 0 < X := side_pos _ _ _ _ _ _
  have hb : 0 < Y := side_pos _ _ _ _ _ _
  have hc := side_pos S x y J f 1
  have hd' := side_pos T x y J g 1
  have hz : 0 < Z := total_pos (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _)
  have h0 : Separate S T x y (outside (S ∪ T) x y J) :=
    fun e h => hs e fun h₀ => h (by simp [outside,h₀])
  have hJ' := outside_nonneg (S ∪ T) x y hJ
  have h₁ := face_parallel hd h0 hJ' hS hT hf hg a b
  have h₂ := face_crossed hd h0 hJ' hS hT hf hg a b
  dsimp only at h₁ h₂
  rw [face_negative,face_negative] at h₂
  have hm : P = face S T U f g a b 1 := by simp only [P,face,spin_one]
  have he : Real.exp (3*L)^3 = Real.exp (9*L) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hp := face_pos S T x y (outside (S ∪ T) x y J) f g
  rw [hm]
  constructor
  · have ht := high hc hd' (Real.exp_pos _) hz (hp _ _ _) (hp _ _ _) (hp _ _ _) h₂
      (hps.single hd hs hf g 1 _).2 (hps.single hd hs hf g a _).1 (hpt.other hd hs f hg b _).1
    rw [he] at ht
    have hm' := (strip_angle hd hs hor).face_le f g a b 1 quarter⁻¹
    refine (mul_le_mul_of_nonneg_right hm' hz.le).trans ?_
    rw [mul_assoc,show 10*L = L + 9*L by ring,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
  have ht := low ha hb hc hd' hz (hp _ _ _) h₁ (hps.single hd hs hf g 1 _).1
    (hps.single hd hs hf g a _).2 (hpt.other hd hs f hg b _).2
  rw [he] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hL]))
    (mul_pos (hp _ _ _) hz).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
