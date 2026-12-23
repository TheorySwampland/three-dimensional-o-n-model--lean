module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Start

/-! Separate a function of the final radii from the marks of a chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ τ : I → ℝ≥0∞} {q : I → ℝ} {l : List (I → ℝ≥0∞)} {X : Reading I} {θ : ℝ≥0∞}

theorem mul_split (a b : ℝ≥0∞) (h₀ : θ ≠ 0) (h₁ : θ ≠ ⊤) : a * b ≤ θ * (a*a) + θ⁻¹ * (b*b) := by
  rcases le_total b (θ*a) with h | h
  · exact (mul_le_mul_right h a).trans ((mul_left_comm a θ a).le.trans le_self_add)
  · have ha : a ≤ θ⁻¹ * b := by
      calc a = θ⁻¹ * (θ * a) := by rw [← mul_assoc,ENNReal.inv_mul_cancel h₀ h₁,one_mul]
        _ ≤ θ⁻¹ * b := mul_le_mul_right h _
    exact (mul_le_mul_left ha b).trans ((mul_assoc ..).le.trans le_add_self)

omit [DecidableEq I] in
theorem tally_append (l m : List (I → ℝ≥0∞)) (q r : I → ℝ) :
    tally (l ++ m) q r = tally l q r * tally m q r := by
  simp only [tally,List.map_append,List.prod_append]

/-- All orders of the marks together. -/
theorem final_total (hq : 0 ≤ q) (l : List (I → ℝ≥0∞)) :
    final g σ [] τ (tally l q) q = (l.permutations.map fun m => load g σ m τ q).sum := by
  have h := final_tally g (σ := σ) (τ := τ) hq l (X := fun _ => 1) measurable_const
  simpa only [mul_one,final_one g hq] using h

/-- A function of the final radii is separated from the marks. -/
theorem final_split (hq : 0 ≤ q) (l : List (I → ℝ≥0∞)) (hX : Measurable X) (h₀ : θ ≠ 0)
    (h₁ : θ ≠ ⊤) : final g σ l τ X q ≤
      θ * final g σ [] τ (tally (l ++ l) q) q + θ⁻¹ * final g σ [] τ (fun r => X r * X r) q := by
  refine (final_order g hq l hX).trans ?_
  have hm := measurable_tally (l ++ l) q
  have hx : Measurable fun r => X r * X r := hX.mul hX
  rw [← final_scale g hm,← final_scale g hx,← final_add g (hm.const_mul θ)]
  refine final_mono g hq fun r _ _ => ?_
  rw [tally_append]
  exact mul_split _ _ h₀ h₁
end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
