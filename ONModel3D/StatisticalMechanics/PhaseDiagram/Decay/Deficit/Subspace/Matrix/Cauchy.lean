module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Product
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Polynomial

/-! Conditional Cauchy in a fixed coarse component and the second moment over the past. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory ProbabilityTheory Finset Table.Partition
open Table.Moment (Bounded integral_mul_sq_le integral_dev_pow_le sq_integral_le dev)

variable {I J Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I] [Fintype J] {U : I → Ω → ℝ} {G : J → Ω → ℝ} {X : Ω → ℝ} {v : ℝ}

/-- The squared length of the correlations with one reading is at most the
operator bound on the second moment matrix times the reading's second moment. -/
theorem correlation (hX : Bounded X) (hG : ∀ j, Bounded (G j))
    (h : Bound (fun i j => ∫ σ, G i σ * G j σ ∂μ) v) :
    (∑ j, (∫ σ, X σ * G j σ ∂μ)^2) ≤ v * ∫ σ, X σ ^ 2 ∂μ := by
  let w (j) := ∫ σ, X σ * G j σ ∂μ
  let Y (σ) := ∑ j, G j σ * w j
  have hy : Bounded Y := Bounded.sum _ fun j => (hG j).mul_const _
  have h₁ : (∫ σ, X σ * Y σ ∂μ) = size w ^ 2 := by
    simp only [Y, mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ fun j _ => ((hX.mul (hG j)).mul_const _).integrable _, size_sq]
    exact sum_congr rfl fun j _ => by rw [integral_mul_const, sq]
  have h₂ : (∫ σ, Y σ ^ 2 ∂μ) ≤ v * size w ^ 2 := by
    have he (σ : Ω) : Y σ ^ 2 = ∑ i, ∑ j, G i σ * G j σ * w i * w j := by
      unfold Y
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have hb (i j) := ((((hG i).mul (hG j)).mul_const (w i)).mul_const (w j)).integrable μ
    simp_rw [he]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hb i j,
      sq, ← mul_assoc]
    refine le_trans ?_ ((le_abs_self _).trans (h.2 w w))
    refine Eq.le (sum_congr rfl fun i _ => ?_)
    rw [integral_finsetSum _ fun j _ => hb i j]
    exact sum_congr rfl fun j _ => by rw [integral_mul_const, integral_mul_const]
  have hv := h.1
  have hx : 0 ≤ ∫ σ, X σ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h₃ := (integral_mul_sq_le μ hX hy).trans (mul_le_mul_of_nonneg_left h₂ hx)
  rw [h₁, ← mul_assoc, mul_comm _ v, sq (size w ^ 2)] at h₃
  change (∑ j, w j ^ 2) ≤ _
  rw [← size_sq]
  rcases (sq_nonneg (size w)).eq_or_lt with he | he
  · exact he.symm.trans_le (mul_nonneg hv hx)
  · exact le_of_mul_le_mul_right h₃ he

variable {κ : Kernel Ω Ω} [IsMarkovKernel κ]

theorem energy_point (hU : ∀ i, Bounded (U i)) (hG : ∀ j, Bounded (G j))
    (a : ℕ) (σ : Ω) (h : Bound (fun i j => ∫ τ, G i τ * G j τ ∂κ σ) v) :
    energy κ U G a σ ≤ 2 * 4^a * (v * ∫ τ, squares U τ ^ a ∂κ σ) := by
  let d (i : I) (τ : Ω) := U i τ - ∫ ξ, U i ξ ∂κ σ
  let Y (w : Fin a → I) (τ : Ω) := ∏ k, d (w k) τ
  have hY (w) : Bounded (Y w) := Bounded.prod _ fun k => (hU (w k)).sub (.const _)
  have he (τ) : (∑ i, d i τ ^ 2)^a = ∑ w, Y w τ ^ 2 := by
    rw [Fintype.sum_pow]
    exact sum_congr rfl fun w _ => prod_pow univ 2 (fun i => d (w i) τ)
  refine (sum_le_sum (fun w _ => correlation (hY w) hG h)).trans ?_
  rw [← mul_sum, ← integral_finsetSum _ fun w _ => ((hY w).pow _).integrable _]
  simp_rw [← he]
  have h₁ := integral_dev_pow_le (κ σ) (u := fun τ i => U i τ) hU a
  exact (mul_le_mul_of_nonneg_left h₁ h.1).trans_eq (by unfold squares; ring)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : ℤ}

theorem rms_draw {F : SpinConfiguration N → ℝ} (h : Bounded F) :
    rms ν.toMeasure (fun σ => ∫ τ, F τ ∂draw ν p σ) ≤ rms ν.toMeasure F := by
  refine Real.sqrt_le_sqrt ?_
  rw [← integral_draw ν p (h.pow 2)]
  exact integral_mono ((((h.comp measurable_snd).kernel (draw ν p)).pow 2).integrable _)
    ((((h.pow 2).comp measurable_snd).kernel (draw ν p)).integrable _)
    (fun σ => sq_integral_le _ h)

/-- The conditional Cauchy estimate at the fine end of the dyadic expansion.
A second moment of the random majorant suffices for the zero-field prior. -/
theorem energy_op {U : I → SpinConfiguration N → ℝ} {G : J → SpinConfiguration N → ℝ}
    (hU : ∀ i, Bounded (U i)) (hG : ∀ j, Bounded (G j))
    {V : SpinConfiguration N → ℝ} (hV : Bounded V)
    (h : ∀ σ, Bound (fun i j => ∫ τ, G i τ * G j τ ∂draw ν p σ) (V σ)) (a : ℕ) :
    energyNorm ν.toMeasure (draw ν p) U G a ^ 2 ≤
      2 * 4^a * (rms ν.toMeasure V * Real.sqrt (∫ σ, squares U σ ^ (2*a) ∂ν.toMeasure)) := by
  let κ := draw ν p
  have h₁ := (squares_bounded hU).pow a
  have h₂ := (h₁.comp measurable_snd).kernel κ
  have h₃ := (hV.mul h₂).const_mul (2 * 4^a)
  rw [energyNorm, Real.sq_sqrt (integral_nonneg (energy_nonneg _ _ _ _))]
  refine (integral_mono ((energy_bounded κ hU hG a).integrable _)
    (h₃.integrable _) fun σ => energy_point hU hG a σ (h σ)).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((rms_product hV h₂).trans
    (mul_le_mul_of_nonneg_left ((rms_draw (p := p) h₁).trans_eq ?_) (rms_nonneg _ _)))
    (by positivity)
  simp only [rms, ← pow_mul, mul_comm a 2]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
