module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Covariance
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianMoment
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Even

/-! The fourth moments of the two blocks in units of the variance. For
nonnegative weights the Gaussian bound of the exponential moment contains
exactly the variance of the same sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The constant of the eighth moment. -/
def eighth : ℝ := 2 * (4 * Real.exp 1 * 4) ^ 4

theorem eighth_pos : 0 < eighth := by unfold eighth; positivity

theorem component_moment (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (S : Finset Site)
    {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) (k i : Fin N) :
    (∫ σ, weightedSpin S f σ k ^ 8 ∂ν.toMeasure) ≤
      eighth * (∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure) ^ 4 := by
  have hs := spinSymmetric_of_isotropic h.isotropic
  let V := ∫ σ, weightedSpin S f σ k ^ 2 ∂ν.toMeasure
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have he := even_integral_le_of_exp ν (X := fun σ => weightedSpin S f σ k)
    (continuous_weightedSpin_apply N S f k) (Real.sqrt_nonneg V) (Real.sq_sqrt hV).ge
    (fun t => (QuantumFieldTheory.SpinField.OrderedPhase.Flat.integral_exp_weightedSpin_le hs
      h.stationary (Flat.boundary_input hN h).1.pressure S f hf k t).trans (Real.exp_le_exp.mpr (by
        rw [mul_pow, Real.sq_sqrt hV]
        exact half_le_self (mul_nonneg (sq_nonneg _) hV)))) 4
  rw [show √V ^ (2 * 4) = (√V ^ 2) ^ 4 by ring, Real.sq_sqrt hV] at he
  have hk : V = ∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure := mean_square hs k i
  rw [hk] at he
  exact_mod_cast he

theorem block_moment (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (S : Finset Site)
    {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) (A : Finset (Fin N)) (i : Fin N) :
    (∫ σ, (∑ k ∈ A, weightedSpin S f σ k ^ 2) ^ 4 ∂ν.toMeasure) ≤
      (N:ℝ) ^ 4 * eighth * (∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure) ^ 4 := by
  set V := ∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure with hV
  have hc (k : Fin N) := continuous_weightedSpin_apply N S f k
  have hA : (A.card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin _)
  have h1 (σ : SpinConfiguration N) : (∑ k ∈ A, weightedSpin S f σ k ^ 2) ^ 4 ≤
      (N:ℝ) ^ 3 * ∑ k ∈ A, weightedSpin S f σ k ^ 8 := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    have h2 := pow_sum_div_card_le_sum_pow (s := A) (f := fun k => weightedSpin S f σ k ^ 2)
      (fun k _ => sq_nonneg _) 3
    have hpos : (0:ℝ) < A.card := by exact_mod_cast hne.card_pos
    rw [div_le_iff₀ (by positivity)] at h2
    simp only [← pow_mul, Nat.reduceAdd, Nat.reduceMul] at h2
    refine h2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hA 3)
      (Finset.sum_nonneg fun k _ => by positivity)
  have hc8 (k : Fin N) : Continuous fun σ : SpinConfiguration N => weightedSpin S f σ k ^ 8 :=
    (hc k).pow 8
  have hcs : Continuous fun σ : SpinConfiguration N =>
      (∑ k ∈ A, weightedSpin S f σ k ^ 2) ^ 4 :=
    (continuous_finsetSum _ fun k _ => (hc k).pow 2).pow 4
  have hcr : Continuous fun σ : SpinConfiguration N =>
      (N:ℝ) ^ 3 * ∑ k ∈ A, weightedSpin S f σ k ^ 8 :=
    continuous_const.mul (continuous_finsetSum _ fun k _ => hc8 k)
  refine (integral_mono (integrable ν hcs) (integrable ν hcr) h1).trans ?_
  rw [integral_const_mul, mean_sum A hc8]
  have h3 : ∑ k ∈ A, (∫ σ, weightedSpin S f σ k ^ 8 ∂ν.toMeasure) ≤ N * (eighth * V ^ 4) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => component_moment hN h S hf k i).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hA (mul_nonneg eighth_pos.le (by positivity))
  calc _ ≤ (N:ℝ) ^ 3 * (N * (eighth * V ^ 4)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem source_moment (h : Setting β ν i j) : SourceMoment i j ν := by
  refine ⟨(N:ℝ) ^ 4 * eighth, fun φ hφ R hR => ?_⟩
  obtain ⟨S, -, hS⟩ := exists_sites (N := N) hφ.compact hR
  have hN : 2 ≤ N.val := by have := h.lower; omega
  have hb (A : Finset (Fin N)) :=
    block_moment hN h.state S (f := weight φ R) (fun x => hφ.nonneg _) A i
  rw [front_eq hS, rest_eq hS]
  simp only [variance, hS]
  constructor
  · have := hb {i, j}
    simp only [Finset.sum_pair h.ne] at this
    exact this
  · simpa only [others, Even.neg_pow (by decide : Even 4)] using
      hb (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
