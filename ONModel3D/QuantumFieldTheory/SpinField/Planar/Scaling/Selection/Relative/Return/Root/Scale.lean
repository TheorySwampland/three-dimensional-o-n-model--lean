module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Critical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The matched single-root prediction moment has a square-root
precision loss at the level of norms, uniformly in the moment order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Equator.Window.Bridge Equator.Window.Bridge.High Equator.Window.Prediction

private noncomputable def precisionCoeff (n : ℕ) (C ν D : ℝ) : ℝ :=
  (1+tariff n) * D^2 * C^2 / Profile.tolerance C ν

private theorem shrink_le (n : ℕ) (C ν D E : ℝ) :
    shrink n C ν (E*D^2) ≤
      Real.sqrt (4*(1+|precisionCoeff n C ν D|)) * Real.sqrt (1+|E|) := by
  let c := precisionCoeff n C ν D
  let B := (1+|c|)*(1+|E|)
  have hB₁ : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
  have hB₂ : |c*E| ≤ B := by
    rw [abs_mul]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
      (abs_nonneg _) (by positivity)
  have h₁ := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hB₁ 2
  have h₂ : (c*E)^2 ≤ B^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hB₂ 2
  have hc : (((1+tariff n)*(E*D^2))*C^2 / Profile.tolerance C ν) = c*E := by
    unfold c precisionCoeff
    ring
  rw [shrink, hc, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt (le_of_sq_le_sq ?_ (by positivity))
  rw [Real.sq_sqrt (by positivity)]
  have h₃ : 4*(1+|precisionCoeff n C ν D|)*(1+|E|) = 4*B := by
    unfold B c
    ring
  rw [h₃]
  nlinarith only [h₁, h₂]

theorem estimate {μ : ProbabilityMeasure (SpinConfiguration 2)}
    (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist)
    {n : ℕ} (hn : 0 < n) (he : Even n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (R : ℕ) {Λ : Finset Site} {ι : Type} [Fintype ι]
      {E : ℝ} (Y : Channel ↥Λ ι) (L : Finset ↥Λ) (i : Fin 2) (x : ↥Λ),
      move x.val (box (R+1)) ⊆ Λ →
      (∀ y ∈ L, y.val ∉ move x.val (box R)) →
      (∀ k, 0 ≤ Y.amp k) → (∀ k, Y.price k ≤ E / boxSum μ R) →
      Y.estimate (freeGraph betaChi_pos.le Λ) L (coord i x) n ≤
        (K * Real.sqrt (1+|E|) * Equator.Window.Prediction.magnetic μ R)^n := by
  obtain ⟨η,hη,c,hc,B,_,hg⟩ := Thermal.Length.Remote.growth ht
  obtain ⟨D,C,ν,hD,hG,ha⟩ := exists_profile hμ (one_arm hμ ht) hη hc hg
  let K := max 1 (4*C*C * Real.sqrt (4*(1+|precisionCoeff n C ν D|)) * D)
  refine ⟨K,le_max_left ..,fun R Λ ι _ E Y L i x hx hL hY hE => ?_⟩
  have hC := zero_lt_one.trans_le hG.one
  have hD' := zero_lt_one.trans_le hD
  have hM := magnetic_pos hμ R
  have hb : betaChi ∈ Set.Icc 0 betaChi := ⟨betaChi_pos.le,le_rfl⟩
  have hprice (k : ↥Λ) : Y.price k ≤
      (E*D^2) / (((R:ℝ)+1)^3 * (D*Equator.Window.Prediction.magnetic μ R)^2) := by
    rw [Equator.Window.Prediction.volume hμ, mul_comm (D^2),
      mul_div_mul_right _ _ (pow_ne_zero 2 hD'.ne')]
    exact hE k
  have hm := Y.estimate_bound (freeGraph betaChi_pos.le Λ) L he
    (coord_cont i x) (Channel.coord_bound i x) (fun ξ =>
      at_precision hn he hb hG ha Y L ξ hx hL hY hprice i)
  have hs₀ := (shrink_pos n C ν (E*D^2)).le
  refine hm.trans (pow_le_pow_left₀ (by positivity) ?_ n)
  calc
    _ ≤ 4*C*C * (Real.sqrt (4*(1+|precisionCoeff n C ν D|)) *
        Real.sqrt (1+|E|)) * (D*Equator.Window.Prediction.magnetic μ R) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (shrink_le n C ν D E) (by positivity)) (by positivity)
    _ = (4*C*C * Real.sqrt (4*(1+|precisionCoeff n C ν D|)) * D) *
        Real.sqrt (1+|E|) * Equator.Window.Prediction.magnetic μ R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)) hM.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root
end
