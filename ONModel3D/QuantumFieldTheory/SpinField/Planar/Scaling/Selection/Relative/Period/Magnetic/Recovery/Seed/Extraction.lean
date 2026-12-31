module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Apply
public import Mathlib.Tactic.Positivity

/-! A common analytic operator followed by bounded coefficient extraction retains its exponential rate on all finite jets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset
open Magnetic.Germ (sample specialize formal)
open scoped Classical Matrix

variable {ι I J X : Type} {M n : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]


variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def factor (n : ℕ) := ∑ k : Index n, ∑ i : Index n, ∑ j : Index n,
  ‖component k (basis n i * basis n j)‖

theorem factor_nonneg (n : ℕ) : 0 ≤ factor n := by
  unfold factor
  positivity

theorem apply_bound (A : Values n (X →L[ℝ] Y)) :
    ‖Recovery.apply A‖ ≤ factor n * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (factor_nonneg n) (norm_nonneg _))
    fun v => (pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg (factor_nonneg n) (norm_nonneg _)) (norm_nonneg _))).mpr fun k => ?_
  let c (l : Index n) := ∑ i : Index n, ∑ j : Index n, ‖component l (basis n i * basis n j)‖
  have h : c k ≤ factor n :=
    single_le_sum (f := c) (fun i _ => by unfold c; positivity) (mem_univ k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (norm_nonneg _)) (norm_nonneg _))
  · rw [apply_at]
    unfold c
    simp only [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (((A i).le_opNorm (v j)).trans
      (mul_le_mul (norm_le_pi_norm A i) (norm_le_pi_norm v j)
        (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)

variable [Fintype ι] [DecidableEq ι] [CompleteSpace Y] [CompleteSpace Z]
    {F : ι → MvPowerSeries ι ℝ} (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    {x : (ι → ℝ) → Z} {γ : ℝ}

theorem residual_bound (hx : AnalyticAt ℝ x 0) (hg : 0 < γ)
    (T : ℕ → Z →L[ℝ] X →L[ℝ] Y) (hT : ∀ (j : ℕ) (z : Z), ‖T j z‖ ≤ ‖z‖ * (γ⁻¹)^j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      ‖Recovery.apply (expand hn ψ (T j ∘ x))‖ ≤ C * (γ⁻¹)^j := by
  refine ⟨factor n * ‖expand hn ψ x‖, mul_nonneg (factor_nonneg n) (norm_nonneg _),fun j => ?_⟩
  rw [expand_map hn ψ hx,mul_assoc]
  refine (apply_bound _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_) (factor_nonneg n))
  exact (hT j _).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ i) (by positivity))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
