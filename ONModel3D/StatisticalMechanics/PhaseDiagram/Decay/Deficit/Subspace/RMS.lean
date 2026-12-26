module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Sample
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Matrix

/-! Second moment estimates for finite sums of random lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Table.Partition
open Table.Moment (Bounded integral_mul_sq_le)

variable {I Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

theorem bounded_root (h : Bounded X) : Bounded fun σ => Real.sqrt (X σ) := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨h.meas.sqrt, Real.sqrt C, fun σ => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC σ))

theorem bounded_size [Fintype I] {U : Ω → I → ℝ} (h : ∀ i, Bounded (fun σ => U σ i)) :
    Bounded (fun σ => size (U σ)) :=
  bounded_root (Bounded.sum _ fun i => (h i).pow 2)

/-- Second moment norm of a bounded reading. -/
def rms (μ : Measure Ω) (X : Ω → ℝ) : ℝ := Real.sqrt (∫ σ, X σ^2 ∂μ)

theorem rms_nonneg (μ : Measure Ω) (X : Ω → ℝ) : 0 ≤ rms μ X := Real.sqrt_nonneg _

theorem rms_sq (μ : Measure Ω) (X : Ω → ℝ) : rms μ X ^ 2 = ∫ σ, X σ ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem rms_scalar {a : ℝ} (ha : 0 ≤ a) (μ : Measure Ω) (X : Ω → ℝ) :
    rms μ (fun σ => a * X σ) = a * rms μ X := by
  simp only [rms, mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

variable [IsFiniteMeasure μ]

theorem rms_mono (hX : Bounded X) (hY : Bounded Y) (h : ∀ σ, |X σ| ≤ Y σ) :
    rms μ X ≤ rms μ Y :=
  Real.sqrt_le_sqrt <| integral_mono ((hX.pow 2).integrable _) ((hY.pow 2).integrable _)
    fun σ => sq_le_sq.mpr ((h σ).trans (le_abs_self _))

theorem rms_product (hX : Bounded X) (hY : Bounded Y) :
    (∫ σ, X σ * Y σ ∂μ) ≤ rms μ X * rms μ Y := by
  rw [rms, rms, ← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (integral_mul_sq_le μ hX hY)

theorem rms_add (hX : Bounded X) (hY : Bounded Y) :
    rms μ (fun σ => X σ + Y σ) ≤ rms μ X + rms μ Y := by
  refine (sq_le_sq₀ (rms_nonneg _ _) (add_nonneg (rms_nonneg _ _) (rms_nonneg _ _))).mp ?_
  rw [rms_sq, add_sq, rms_sq, rms_sq]
  simp_rw [add_sq]
  have h₁ := (hX.pow 2).integrable μ
  have h₂ := ((hX.const_mul 2).mul hY).integrable μ
  rw [integral_add (f := fun σ => X σ^2 + 2 * X σ * Y σ) (h₁.add h₂) ((hY.pow 2).integrable _), integral_add h₁ h₂]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (rms_product hX hY) (by norm_num))) le_rfl

theorem rms_sum (s : Finset I) {U : I → Ω → ℝ} (h : ∀ i, Bounded (U i)) :
    rms μ (fun σ => ∑ i ∈ s, U i σ) ≤ ∑ i ∈ s, rms μ (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rms]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (rms_add (h i) (Bounded.sum s h)).trans (add_le_add le_rfl ih)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
