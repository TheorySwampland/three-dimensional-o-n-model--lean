module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Rank.Tensor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Rank.Tensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Rect.Pair
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Square.Trace

/-! The two time vectors give a Hilbert–Schmidt contraction, and
contracting the unused side legs gives a trace norm contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix StatisticalMechanics.PhaseDiagram.Decay.Deficit

private def timeFactor {I J E F : Type} (σ : I × J ≃ E × F) (f : E → ℝ) (g : F → ℝ) :
    Matrix I J ℝ := Matrix.of fun i j => f (σ (i,j)).1 * g (σ (i,j)).2

private theorem timeFactor_trace {I J E F : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype F]
    (σ : I × J ≃ E × F) {f : E → ℝ} {g : F → ℝ}
    (hf : ∑ i, (f i)^2 ≤ 1) (hg : ∑ j, (g j)^2 ≤ 1) :
    ((timeFactor σ f g)ᵀ * timeFactor σ f g).trace ≤ 1 := by
  rw [Schatten.trace_transpose_mul_eq]
  simp only [timeFactor,Matrix.of_apply,← pow_two]
  exact (((Equiv.prodComm J I).trans σ).sum_comp
    (fun p => (f p.1 * g p.2)^2)).le.trans (product_square_le_one hf hg)

private def sideFactor {K O : Type} [Fintype O] (f g : K × O → ℝ) : Matrix K K ℝ :=
  (Matrix.of (fun (o : O) (k : K) => f (k,o)))ᵀ * Matrix.of (fun o k => g (k,o))

private theorem sideFactor_mass {K O : Type} [Fintype K] [DecidableEq K] [Fintype O]
    {f g : K × O → ℝ} (hf : ∑ o, (f o)^2 ≤ 1) (hg : ∑ o, (g o)^2 ≤ 1) :
    mass (sideFactor f g) ≤ 1 := by
  let A : Matrix O K ℝ := Matrix.of fun o k => f (k,o)
  let B : Matrix O K ℝ := Matrix.of fun o k => g (k,o)
  have hA : (A*Aᵀ).trace ≤ 1 := by
    rw [trace_mul_comm,Schatten.trace_transpose_mul_eq]
    simpa only [A,Matrix.of_apply,← pow_two] using hf
  have hB : (B*Bᵀ).trace ≤ 1 := by
    rw [trace_mul_comm,Schatten.trace_transpose_mul_eq]
    simpa only [B,Matrix.of_apply,← pow_two] using hg
  have ha : Real.sqrt ((A*Aᵀ).trace) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hA
  have hb : Real.sqrt ((B*Bᵀ).trace) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hB
  exact (mass_pair A B).trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _) ha).trans hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
