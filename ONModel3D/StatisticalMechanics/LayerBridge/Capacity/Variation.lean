module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Turn
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Integration by parts under a site-dependent rotation in
ising-ii/center.md, lines 29–35 and os/vector/shell.md, lines 29–44. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Filter MeasureTheory LeeYang PhaseDiagram

variable {I : Type*} [Fintype I] {N : ℕ+} {a j : Fin N} {r : I → ℝ}
    {F G H D : (I → Spin N) → ℝ}

theorem turn_measurePreserving (a j : Fin N) (r : I → ℝ) (t : ℝ) :
    MeasurePreserving (turn a j r t) (prior I N) (prior I N) :=
  measurePreserving_pi (fun _ : I => sphereLaw N) (fun _ => sphereLaw N)
    (f := fun i => rotateSpin ((generator a j).rotation (t * r i)))
    (fun _ => rotateSpin_measurePreserving _)

theorem integral_turn (a j : Fin N) (r : I → ℝ) (t : ℝ) (F : (I → Spin N) → ℝ) :
    (∫ σ, F (turn a j r t σ) ∂prior I N) = ∫ σ, F σ ∂prior I N := by
  let U : (I → Spin N) ≃ₜ (I → Spin N) :=
    Homeomorph.piCongrRight fun i => rotateSpin ((generator a j).rotation (t * r i))
  exact (turn_measurePreserving a j r t).integral_comp U.measurableEmbedding F

theorem variation (hH : Continuous H) (hD : Continuous D) (hF : Continuous F) (hG : Continuous G)
    (hd : Changes a j r H D) (hf : Changes a j r F G) :
    mean H G = -mean H (fun σ => F σ * D σ) := by
  let A (σ : I → Spin N) := F σ * Real.exp (H σ)
  let B (σ : I → Spin N) := (G σ + F σ * D σ) * Real.exp (H σ)
  have hA : Continuous A := hF.mul hH.rexp
  have hB : Continuous B := (hG.add (hF.mul hD)).mul hH.rexp
  have hAB (t : ℝ) (σ : I → Spin N) :
      HasDerivAt (fun z => A (turn a j r z σ)) (B (turn a j r t σ)) t := by
    refine ((hf t σ).mul (hd t σ).exp).congr_deriv ?_
    simp only [B, add_mul, mul_comm, mul_assoc]
  have h := Infrared.hasDerivAt_integral_compact (μ := prior I N)
    (fun t σ => A (turn a j r t σ)) (fun t σ => B (turn a j r t σ))
    (fun _ => hA.comp ((continuous_turn a j r).comp (continuous_const.prodMk continuous_id)))
    (hB.comp (continuous_turn a j r)) hAB 0
  have hz := h.unique ((hasDerivAt_const (0 : ℝ) (∫ σ, A σ ∂prior I N)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => integral_turn a j r t A))
  simp only [turn_zero] at hz
  rw [← add_eq_zero_iff_eq_neg, ← mean_add H (G := fun σ => F σ * D σ) hG (hF.mul hD) hH]
  exact (congrArg (· / LeeYang.partition H) hz).trans (zero_div _)

theorem mean_derivative_zero (hH : Continuous H) (hD : Continuous D) (hd : Changes a j r H D) :
    mean H D = 0 := by
  have hf : Changes a j r (fun _ => 1) (fun _ => 0) := fun t _ => hasDerivAt_const t 1
  have h := variation hH hD continuous_const continuous_const hd hf
  simpa only [one_mul, mean_const hH, eq_neg_iff_add_eq_zero, zero_add] using h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
