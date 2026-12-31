module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Values
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure


/-! A finite real coordinate description of a multilinear expression
on complex jets. The same formula works on graph masses and on
the integrals of graph masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Module Finset
open Network
open scoped Classical

variable {n k : ℕ} {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def factor (σ : Fin k → Index n) : Jet ℂ n := ∏ i, basis n (σ i)

def multiply (n : ℕ) (f : (Fin k → X) → Y) (U : Fin k → Values n X) : Values n Y :=
  fun j => ∑ σ : Fin k → Index n, component j (factor σ) • f (fun i => U i (σ i))

theorem test_multiply (f : (Fin k → X) → Y) (U : Fin k → Values n X)
    (L : Dual ℝ (Jet ℂ n)) :
    test (multiply n f U) L =
      ∑ σ : Fin k → Index n, L (factor σ) • f (fun i => U i (σ i)) := by
  simp only [test,multiply,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • f (fun i => U i (σ i))) ?_
  have he := congrArg L (assemble (factor σ))
  simp only [map_sum,map_smul,smul_eq_mul] at he
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans he

theorem evaluate_multiply (f : (Fin k → X) → Y) (U : Fin k → Values n X)
    (T : Y →L[ℝ] ℝ) :
    evaluate (multiply n f U) T =
      ∑ σ : Fin k → Index n, T (f (fun i => U i (σ i))) • factor σ := by
  simp only [evaluate,multiply,map_sum,map_smul,smul_eq_mul,Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  conv_rhs => rhs; rw [← assemble (factor σ)]
  rw [Finset.smul_sum]
  exact sum_congr rfl fun i _ => by rw [smul_smul,mul_comm]

variable {Ω : Type} [MeasurableSpace Ω]

def read (V : Values n (N Ω)) (t : Values n (Table.Map Ω)) : Jet ℂ n :=
  ∑ j, basis n j * evaluate V ((N.eval Ω).flip (t j))

theorem read_eq (V : Values n (N Ω)) (t : Values n (Table.Map Ω)) :
    read V t = ∑ j, ∑ i, N.eval Ω (V i) (t j) • (basis n j * basis n i) := by
  simp only [read,evaluate,Finset.mul_sum,mul_smul_comm,ContinuousLinearMap.flip_apply]

theorem read_multiply (f : (Fin k → X) → N Ω) (U : Fin k → Values n X)
    (t : Values n (Table.Map Ω)) :
    read (multiply n f U) t = ∑ j, ∑ σ : Fin k → Index n,
      N.eval Ω (f (fun i => U i (σ i))) (t j) • (basis n j * factor σ) := by
  simp only [read,evaluate_multiply,Finset.mul_sum,mul_smul_comm,ContinuousLinearMap.flip_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
