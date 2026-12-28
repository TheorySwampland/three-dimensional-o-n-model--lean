module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control

/-! # Fourth moment truncation before prediction on a wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction NonGaussian MeasureTheory Filter
open Construction.Displacement.Report (wall)

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ} {m n r : ℕ}

open StatisticalMechanics (updateLaw free_isGibbs integral_update_of_gibbs)
open Displacement.Odd (bounded_pow)

variable {X Y : Observable} {M : ℝ}

theorem contraction (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (r : ℕ) :
    (∫ σ, |wall r X σ|^2 ∂ν.toMeasure) ≤ ∫ σ, |X σ|^2 ∂ν.toMeasure := by
  let Λ := box (r-1)
  have hX' := bounded_pow hX 2
  rw [integral_update_of_gibbs (free_isGibbs hν) Λ (hX'.integrable ν)]
  refine integral_mono ((bounded_pow (hX.gibbsAverage Λ) 2).integrable ν)
    ((hX'.gibbsAverage Λ).integrable ν) (fun σ => ?_)
  simp only [wall, gibbsAverage, sq_abs]
  exact Mesh.Grid.sq_average_le (hX.integrable (updateLaw betaChi Λ σ))
    ((Mesh.Grid.bounded_sq hX).integrable _)

theorem linearity (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (r : ℕ)
    (M : ℝ) : wall r (X - M • Y) = wall r X - M • wall r Y := by
  funext σ
  let μ := updateLaw betaChi (box (r-1)) σ
  have he := integral_sub (hX.integrable μ) ((hY.smul M).integrable μ)
  simpa only [wall, gibbsAverage, μ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    integral_const_mul] using he

/-- Keep a unit input to the report, dropping the part above the cut. -/
def truncate (M : ℝ) (X : Observable) : Observable :=
  fun σ => if |X σ| ≤ M then X σ / M else 0

theorem measurable_truncate (hX : Measurable X) (M : ℝ) :
    Measurable (truncate M X) :=
  Measurable.ite (measurableSet_le hX.abs measurable_const) (hX.div_const M) measurable_const

theorem support_truncate (M : ℝ) {S : Set Site} (hX : DependsOn X S) :
    DependsOn (truncate M X) S :=
  fun _ _ h => congrArg (fun x => if |x| ≤ M then x / M else 0) (hX h)

theorem bound_truncate (hM : 0 < M) (X : Observable) (σ : SpinConfiguration 2) :
    |truncate M X σ| ≤ 1 := by
  unfold truncate
  split
  · rwa [abs_div, abs_of_pos hM, div_le_one hM]
  · simp

theorem truncation_point (hM : 0 < M) (X : Observable) (σ : SpinConfiguration 2) :
    |X σ - M * truncate M X σ|^2 ≤ M⁻¹ ^ 2 * |X σ|^4 := by
  unfold truncate
  split
  · rw [mul_div_cancel₀ _ hM.ne', sub_self, abs_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · next h =>
    rw [mul_zero, sub_zero]
    have hb := pow_le_pow_left₀ hM.le (le_of_not_ge h) 2
    rw [inv_pow, le_inv_mul_iff₀ (sq_pos_of_pos hM)]
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq (by ring)

theorem truncation_wall (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (hM : 0 < M) (h₄ : (∫ σ, |X σ|^4 ∂ν.toMeasure) ≤ 1) (r : ℕ) :
    (∫ σ, |wall r X σ - M * wall r (truncate M X) σ|^2 ∂ν.toMeasure) ≤ M⁻¹ ^ 2 := by
  have ht : IsBoundedObservable (truncate M X) :=
    ⟨measurable_truncate hX.1 M, 1, bound_truncate hM X⟩
  have hb := hX.sub (ht.smul M)
  have he := contraction hν hb r
  rw [linearity hX ht] at he
  refine he.trans ((integral_mono ((bounded_pow hb 2).integrable ν)
    (((bounded_pow hX 4).integrable ν).const_mul (M⁻¹ ^ 2))
    (truncation_point hM X)).trans ?_)
  rw [integral_const_mul]
  exact (mul_le_of_le_one_right (sq_nonneg _) h₄)

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
