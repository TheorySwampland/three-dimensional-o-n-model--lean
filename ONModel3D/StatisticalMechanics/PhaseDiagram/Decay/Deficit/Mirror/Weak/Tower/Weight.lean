module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Tower.Frame

/-! The ordinary weight bound for histories that use two tests for renewal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

open Cumulant.Model (Input startDress)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open Merge (scale width errors weightCap)

variable [Fintype ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a b : Fin N} {β C Z : ℝ}
  {hm : ∀ z, MeasurePreserving (Model.move z) ν.toMeasure ν.toMeasure}

/-- The nonzero edge counts only enter through their total and their contribution to the cost. -/
theorem weight (hp : P.Fits) (hj : (P.M:ℝ)^P.J ≤ P.L) (hd : Family D)
    (hr : Reach (switched P W J x A) 0 P.J (initial D) t s)
    (hz : cost P.M P.L P.ρ P.ε P.J t s ≤ Z) :
    (mixed P W J a b ν hm x A).weight s ≤ weightCap P (Fintype.card ι) Z t := by
  let S := mixed P W J a b ν hm x A
  have hm₀ := hp.M_pos
  have hm₁ : (1:ℝ) ≤ P.M := by exact_mod_cast (by have := hp.three; omega : 1 ≤ P.M)
  have hl := hp.L
  have hβ := hp.β
  have hΛ := hp.one
  let B : ℝ := 16 * P.M * P.Λ^2
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (by linarith) (one_le_pow₀ hΛ)
  have he (l) (h : l ∈ Icc 1 P.J) : S.pay l ^ s.edge l =
      B ^ s.edge l * (P.L / P.M^l)^(P.ε*s.edge l) := by
    have hw := (one_le_div (by positivity : 0 < (P.M:ℝ)^l)).mpr
      ((pow_le_pow_right₀ hm₁ (mem_Icc.mp h).2).trans hj)
    rw [Real.rpow_mul_natCast (by positivity),← mul_pow]
    congr 1
    change 16 * (P.M * max 1 (P.L / P.M ^ l) ^ P.ε) * P.Λ ^ 2 = _
    rw [max_eq_right hw]
    unfold B
    ring
  have hi : range (P.J+1) = insert 0 (Icc 1 P.J) := by ext; simp; omega
  have h₀ : 0 ∉ Icc 1 P.J := by simp
  have he' := Model.edge_total hd hr
  rw [hi,sum_insert h₀,Model.edge_zero hr,zero_add] at he'
  have hc : 0 ≤ cost P.M P.L P.ρ P.ε P.J t s := by unfold cost; positivity
  change (∏ l ∈ range (P.J+1), S.pay l ^ s.edge l) * ∏ k, P.size (s.time k) ≤ _
  rw [hi,prod_insert h₀,Model.edge_zero hr,pow_zero,one_mul,prod_congr rfl he,
    prod_mul_distrib,prod_pow_eq_pow_sum,Model.size_prod hp _ t]
  refine le_trans (b := B^(∑ l ∈ Icc 1 P.J, s.edge l) * (P.β^Fintype.card ι *
    width P (Fintype.card ι) t) * cost P.M P.L P.ρ P.ε P.J t s) (le_of_eq ?_) ?_
  · unfold cost width
    ring
  unfold weightCap
  rw [mul_pow _ P.β,mul_assoc _ (P.β^_) (width _ _ _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb he') (by unfold width; positivity))
    hz hc (by unfold width; positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
