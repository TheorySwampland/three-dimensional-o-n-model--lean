module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Class
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Erase
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mean over the cube group and the colors, for functions of a box.
Only local functions are compared in the free cube, because its outer
spins are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {X Y : Ω → ℝ} {n : ℕ}

theorem turn_bounded (hX : IsBoundedObservable X) (a : Group3) :
    IsBoundedObservable fun σ => X (turn a σ) :=
  ⟨hX.1.comp (turn_continuous a).measurable,hX.2.choose,fun _ => hX.2.choose_spec _⟩

theorem turnMean_bounded (hX : IsBoundedObservable X) : IsBoundedObservable (mean turn X) :=
  (bounded_sum univ fun a _ => turn_bounded hX a).smul _

theorem turnMean_continuous (hX : Continuous X) : Continuous (mean turn X) :=
  continuous_const.mul (continuous_finsetSum _ fun a _ => hX.comp (turn_continuous a))

theorem turnMean_symmetric (b : Group3) (σ : Ω) : mean turn X (turn b σ) = mean turn X σ := by
  refine congrArg ((Fintype.card Group3:ℝ)⁻¹*·) ?_
  simp only [turn_mul]
  exact Fintype.sum_equiv (Equiv.mulRight b) _ _ fun a => rfl

private theorem card_ne : (Fintype.card Group3:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem turnMean_integral (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X) :
    ∫ σ, mean turn X σ ∂ν.toMeasure = ∫ σ, X σ ∂ν.toMeasure := by
  have hi (a : Group3) : ∫ σ, X (turn a σ) ∂ν.toMeasure = ∫ σ, X σ ∂ν.toMeasure := by
    have h := turn_law hν a
    conv_rhs => rw [← h.map_eq]
    exact (integral_map h.measurable.aemeasurable hX.1.aestronglyMeasurable).symm
  unfold mean
  rw [integral_const_mul,integral_finsetSum _ fun a _ => (turn_bounded hX a).integrable _]
  simp only [hi,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ card_ne _

theorem turnMean_support (hX : DependsOn X (box n : Set Site)) :
    DependsOn (mean turn X) (box n : Set Site) := fun _ _ e =>
  congrArg ((Fintype.card Group3:ℝ)⁻¹*·) (sum_congr rfl fun a _ => turn_cube a n hX e)

theorem turnMean_prediction (hX : IsBoundedObservable X) (hs : DependsOn X (box n : Set Site))
    (hn : 1 ≤ n) : prediction (mean turn X) n ≤ prediction X n := by
  have hone (a : Group3) : prediction (fun σ => X (turn a σ)) n = prediction X n := by
    rw [prediction_eq_gibbsAverage (turn_bounded hX a).1,prediction_eq_gibbsAverage hX.1]
    simp only [turn_average a (n-1) hX.1]
    have hG := (hX.gibbsAverage (box (n-1))).1.abs
    have hGs : DependsOn (gibbsAverage (box (n-1)) X) (box n : Set Site) :=
      wall_support hX.1 hs hn le_rfl
    exact turn_free a n hG fun σ τ e => congrArg abs (hGs e)
  have hc : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  have he : mean turn X = (Fintype.card Group3:ℝ)⁻¹ • ∑ a, fun σ => X (turn a σ) := by
    funext σ
    rw [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    rfl
  rw [he,prediction_smul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
  refine (Gap.Screen.Flow.prediction_sum (fun a _ => turn_bounded hX a) n).trans_eq ?_
  simp only [hone,sum_const,card_univ,nsmul_eq_mul]

theorem center_even (hX : Continuous X) :
    center ν (mean turn X) ∈ Even ν := by
  have hb := turnMean_bounded (IsBoundedObservable.of_continuous hX)
  refine ⟨⟨fun a σ => congrArg (· - _) (turnMean_symmetric a σ),?_⟩,
    (turnMean_continuous hX).sub continuous_const⟩
  unfold center
  rw [integral_sub (hb.integrable _) (integrable_const _),integral_const,probReal_univ,one_smul,
    sub_self]

/-- The mean of a symmetric rest costs one factor in the prediction. -/
theorem center_prediction {H : ℝ} (hH : 0 < H) (hp : Thermal.Exclusion.Wall.Prediction.Pin H)
    (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (hs : DependsOn X (box n : Set Site)) (hn : 1 ≤ n) :
    prediction (center ν (mean turn X)) n ≤ (1+H)*prediction X n := by
  have hm := turnMean_bounded hX
  have hmean : |∫ σ, mean turn X σ ∂ν.toMeasure| ≤ H*prediction X n := by
    rw [turnMean_integral hν hX]
    have hG := hX.gibbsAverage (box (n-1))
    have h₁ : ∫ σ, X σ ∂ν.toMeasure = ∫ σ, fromWall n X σ ∂ν.toMeasure :=
      StatisticalMechanics.integral_update_of_gibbs (StatisticalMechanics.free_isGibbs hν)
        (box (n-1)) (hX.integrable ν)
    rw [h₁,prediction_eq_gibbsAverage hX.1]
    exact abs_integral_le_integral_abs.trans (volume_bound hH hp hν hn hG
      (wall_support hX.1 hs hn le_rfl))
  have h₁ := prediction_add_le hm (.of_continuous (continuous_const
    (y := -∫ τ, mean turn X τ ∂ν.toMeasure))) n
  have h₂ : prediction (fun _ : Ω => -∫ τ, mean turn X τ ∂ν.toMeasure) n ≤ H*prediction X n := by
    refine (prediction_le_integral hn measurable_const (integrable_const _)).trans ?_
    rw [integral_const,probReal_univ,one_smul,abs_neg]
    exact hmean
  have h₃ := turnMean_prediction hX hs hn
  have h₄ : center ν (mean turn X) = mean turn X+fun _ : Ω => -∫ τ, mean turn X τ ∂ν.toMeasure :=
    funext fun σ => sub_eq_add_neg _ _
  rw [h₄]
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
