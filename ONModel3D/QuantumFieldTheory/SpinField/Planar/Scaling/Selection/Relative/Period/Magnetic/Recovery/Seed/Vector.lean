module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Pair

/-! A finite linear combination of graph columns with coefficients in the lower jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset
open Magnetic.Germ (sample specialize formal)
open scoped Classical Matrix

variable {ι I J X : Type} {M n : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]

def vector [Fintype I] (c : I → Jet ℂ n) (x : I → Values n X) : Values n X :=
  fun k => ∑ i, ∑ j, component k (c i * basis n j) • x i j

theorem evaluate_vector [Fintype I] (c : I → Jet ℂ n) (x : I → Values n X)
    (f : X →L[ℝ] ℝ) :
    Recovery.evaluate (vector c x) f = ∑ i, c i * Recovery.evaluate (x i) f := by
  simp only [vector,Recovery.evaluate,map_sum,map_smul,smul_eq_mul,sum_smul,mul_sum,mul_smul_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rhs; rw [← assemble (c i * basis n j)]
  rw [Finset.smul_sum]
  exact sum_congr rfl fun k _ => by rw [smul_smul,mul_comm]

theorem pair_vector [Fintype I] (c : I → Jet ℂ n) (x : I → Values n X)
    (f : Values n (X →L[ℝ] ℝ)) :
    pair f (vector c x) = ∑ i, c i * pair f (x i) := by
  simp only [pair,evaluate_vector,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

variable [Fintype ι] [DecidableEq ι] [CompleteSpace X] [Fintype I]
    {F : ι → MvPowerSeries ι ℝ} (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    {x : I → (ι → ℝ) → X} {L : (ι → ℝ) → X →L[ℝ] ℝ}

theorem expand_vector (hx : ∀ i, AnalyticAt ℝ (x i) 0) (hL : AnalyticAt ℝ L 0)
    (c : I → Jet ℂ n) :
    pair (expand hn ψ L) (vector c (fun i => expand hn ψ (x i))) =
      (fun i => Separated.along hn ψ (sample F M (fun z => L z (x i z)))) ⬝ᵥ c := by
  rw [pair_vector]
  exact sum_congr rfl fun i _ => by rw [pair_expand hn ψ hL (hx i),mul_comm]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
