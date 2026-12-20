module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.AngleTilt
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Ratio
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.AlignedLimit

/-! The finite bond-lowering estimate in continuity/state.md, lines
19–23, with the projected environment fixed. Average the conditional
estimate over the actual exterior law only after comparing the ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Hidden

open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)
open Amplitude (regenerate alignedUpdate alignedExterior integral_regenerate integral_alignedUpdate
  continuous_aligned_regenerate continuous_regenerate_pr)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {S : Finset LatticeBond} {d : LatticeBond → ℝ}
    {D : Finset Site} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem regenerate_tilt_bound (hij : i ≠ j) (hβ : 0 ≤ β)
    (H : C(Record i j,ℝ)) (hH : ∀ U, 0 ≤ H U) (hS : Inside S D)
    (hd : ∀ e ∈ S, d e ∈ Set.Icc 0 β) (τ : SpinConfiguration N) :
    let U := pr i j τ
    let a := alignedExterior hij U
    let F := weighted H (planeTilt i j S d)
    |regenerate hij β D U τ F - regenerate hij β D U a F| ≤
      Real.exp (3 * ∑ e ∈ S, d e) * ∑ e ∈ S, d e *
        (regenerate hij β D U a (weighted H (planeBond i j e)) -
          regenerate hij β D U τ (weighted H (planeBond i j e))) := by
  let U := pr i j τ
  dsimp only
  rw [regenerate_planeTilt hij β H τ rfl hS.subset d,
    regenerate_planeTilt_aligned hij β H U hS.subset d,
    ← mul_sub,abs_mul,abs_of_nonneg (hH U)]
  have hr := mul_le_mul_of_nonneg_left
    (ratio_bound hβ hS hd U (XY.bondPhase D (Length.exteriorAngle i j τ))) (hH U)
  refine hr.trans_eq ?_
  rw [mul_left_comm (H U),Finset.mul_sum _ _ (H U),
    ← XY.sum_cut_mul hS.subset d (fun e =>
      regenerate hij β D U (alignedExterior hij U) (weighted H (planeBond i j e)) -
      regenerate hij β D U τ (weighted H (planeBond i j e)))]
  apply congrArg (Real.exp (3 * ∑ e ∈ S, d e) * ·)
  apply Finset.sum_congr rfl
  intro e _
  rw [regenerate_gap hij β H τ rfl e,mul_left_comm]

theorem alignedUpdate_tilt_bound (hij : i ≠ j) (hβ : 0 ≤ β) (hg : IsGibbsState β μ)
    (H : C(Record i j,ℝ)) (hH : ∀ U, 0 ≤ H U) (hS : Inside S D)
    (hd : ∀ e ∈ S, d e ∈ Set.Icc 0 β) :
    let ν := alignedUpdate hij β D μ
    let F := weighted H (planeTilt i j S d)
    |readings μ F - readings ν F| ≤
      Real.exp (3 * ∑ e ∈ S, d e) * ∑ e ∈ S, d e *
        (readings ν (weighted H (planeBond i j e)) -
          readings μ (weighted H (planeBond i j e))) := by
  let ν := alignedUpdate hij β D μ
  let g (F : C(SpinConfiguration N,ℝ)) (τ : SpinConfiguration N) :=
    regenerate hij β D (pr i j τ) τ F
  let k (F : C(SpinConfiguration N,ℝ)) (τ : SpinConfiguration N) :=
    regenerate hij β D (pr i j τ) (alignedExterior hij (pr i j τ)) F
  have hi (F) : Integrable (g F) μ.toMeasure :=
    (continuous_regenerate_pr hij β D F.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj (F) : Integrable (k F) μ.toMeasure :=
    (continuous_aligned_regenerate hij β D F.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hg' (F) : readings μ F = ∫ τ, g F τ ∂μ.toMeasure :=
    (integral_regenerate hij hg D F.continuous).symm
  have hk (F) : readings ν F = ∫ τ, k F τ ∂μ.toMeasure :=
    integral_alignedUpdate hij β D μ F.continuous
  let F := weighted H (planeTilt i j S d)
  let G (e) := weighted H (planeBond i j e)
  let r (e) (τ) := d e * (k (G e) τ - g (G e) τ)
  have hr (e) (_ : e ∈ S) : Integrable (r e) μ.toMeasure :=
    ((hj _).sub (hi _)).const_mul _
  let K := Real.exp (3 * ∑ e ∈ S, d e)
  have hm := integral_mono ((hi F).sub (hj F)).abs
    ((integrable_finsetSum S hr).const_mul K) (fun τ =>
      regenerate_tilt_bound hij hβ H hH hS hd τ)
  change |readings μ F - readings ν F| ≤
    K * ∑ e ∈ S, d e * (readings ν (G e) - readings μ (G e))
  rw [hg',hk,← integral_sub (hi _) (hj _)]
  refine abs_integral_le_integral_abs.trans (hm.trans_eq ?_)
  rw [integral_const_mul,integral_finsetSum S hr]
  apply congrArg (K * ·)
  apply Finset.sum_congr rfl
  intro e _
  rw [hk,hg']
  exact (integral_const_mul _ _).trans
    (congrArg (d e * ·) (integral_sub (hj _) (hi _)))

end Hidden

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
