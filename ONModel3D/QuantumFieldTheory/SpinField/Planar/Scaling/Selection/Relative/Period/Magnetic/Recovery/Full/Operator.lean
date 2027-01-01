module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Shift

/-! On a moving pairing arbitrary coefficients require one scalar
arc identity for each fixed vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset
open Magnetic.Germ (formal specialize)

variable {ι X Y : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ι → MvPowerSeries ι ℝ} {n M : ℕ}

theorem pair_sum (T : Values n (X →L[ℝ] ℝ)) (v : Values n X) :
    pair T v = ∑ j, testAt T (v j) * basis n j := by
  simp only [pair,testAt,evaluate,mul_sum,mul_smul_comm,sum_mul,smul_mul_assoc,
    ContinuousLinearMap.apply_apply]
  rw [sum_comm]

theorem pair_apply (T : Values n (Y →L[ℝ] ℝ)) (A : Values n (X →L[ℝ] Y))
    (v : Values n X) :
    pair T (apply A v) = ∑ j, pair T (fun i => A i (v j)) * basis n j := by
  simp only [pair,Power.swap,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [mul_assoc,mul_comm (basis n j)]
  rfl

variable [CompleteSpace Y] (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    {L : (ι → ℝ) → Y →L[ℝ] ℝ} {A : (ι → ℝ) → X →L[ℝ] Y}

omit [CompleteSpace Y] in
theorem test_expand (hL : AnalyticAt ℝ L 0) (y : Y) :
    testAt (expand hn ψ L) y = specialize ψ (formal (fun z => L z y)) :=
  evaluate_expand hn ψ hL (ContinuousLinearMap.apply ℝ ℝ y)

theorem probe_apply (hL : AnalyticAt ℝ L 0) (hA : AnalyticAt ℝ A 0) (v : Values n X) :
    pair (expand hn ψ L) (apply (expand hn ψ A) v) =
      ∑ j, specialize ψ (formal (fun z => L z (A z (v j)))) * basis n j := by
  rw [pair_apply]
  refine sum_congr rfl fun j _ => ?_
  let C := ContinuousLinearMap.apply ℝ Y (v j)
  have ht := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X →L[ℝ] Y)
    (F := Y) C _).comp hA
  have he := pair_expand hn ψ hL ht
  rw [expand_map hn ψ hA C] at he
  exact congrArg (· * basis n j) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
