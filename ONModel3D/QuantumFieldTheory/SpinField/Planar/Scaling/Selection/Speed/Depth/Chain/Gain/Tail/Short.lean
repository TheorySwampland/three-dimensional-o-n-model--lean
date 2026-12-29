module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Up to the first scale at which the interior wall comparison is
used, a uniform bound on local readings gives a quadratic cutoff cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open MeasureTheory
open Equator.Window.Ramp.Budget.Plan.Scale
open Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

theorem short_shell {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {ν : State} {α C z W d A : ℝ} {l m n : ℕ} {i : Site}
    (g : Growth ν α C) (hl : 1 ≤ l) (hz : |Stair.multiplier ν m l z| ≤ 2)
    (hn : n < 1499) (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → ℝ) (Y : Site → Ω → ℝ)
    (w : Site → ℝ) (hf : Continuous F) (hy : ∀ j ∈ shell m i n, Continuous (Y j))
    (hd : (∫ σ, |F σ| ∂μ) ≤ d) (hY : ∀ j σ, |Y j σ| ≤ 1) (hW : 0 ≤ W)
    (hw : ∀ j ∈ shell m i n, |w j| ≤ (W/(width m:ℝ)^3)/((n:ℝ)+1))
    (hA : ((shell m i n).card:ℝ) ≤ A*((n:ℝ)+1)^3) :
    |z| * (∫ σ, |F σ| * |∑ j ∈ shell m i n, w j * (z * Y j σ)| ∂μ) ≤
      A * rate C * W * d * cost α n / width m := by
  let S := shell m i n
  let b : ℝ := width m
  let R : ℝ := (n:ℝ)+1
  let K := W/b^3/R
  let T := A*W*R^2/b^3
  let U (σ : Ω) := ∑ j ∈ S, w j * (z * Y j σ)
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos _)
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA₀ : 0 ≤ A :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg (α := ℝ) S.card).trans hA) (pow_pos hR 3)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hd₀ : 0 ≤ d := (integral_nonneg fun σ => abs_nonneg (F σ)).trans hd
  have hU (σ : Ω) : |U σ| ≤ |z| * T := by
    calc
      _ ≤ ∑ j ∈ S, |w j * (z * Y j σ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, K*|z| := by
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [abs_mul]
        exact mul_le_mul (hw j hj) (mul_le_of_le_one_right (abs_nonneg z) (hY j σ))
          (by positivity) hK
      _ = (S.card:ℝ)*(K*|z|) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (A*R^3)*(K*|z|) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = _ := by dsimp [K,T]; field_simp
  have hc : Continuous U :=
    continuous_finsetSum S fun j hj => continuous_const.mul (continuous_const.mul (hy j hj))
  have hi : (∫ σ, |F σ| * |U σ| ∂μ) ≤ (|z| * T)*d := by
    calc
      _ ≤ ∫ σ, (|z| * T) * |F σ| ∂μ := by
        refine integral_mono
          ((hf.abs.mul hc.abs).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((continuous_const.mul hf.abs).integrable_of_hasCompactSupport (.of_compactSpace _))
          fun σ => ?_
        exact (mul_le_mul_of_nonneg_left (hU σ) (abs_nonneg _)).trans_eq (mul_comm _ _)
      _ = (|z| * T) * (∫ σ, |F σ| ∂μ) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have hprice : z^2 ≤ rate C * b^2 := by
    simpa [b] using near_price g hl hz (n := 0) (by decide)
  calc
    _ ≤ |z| * ((|z| * T)*d) := mul_le_mul_of_nonneg_left hi (abs_nonneg z)
    _ = z^2 * (T*d) := by rw [← sq_abs z]; ring
    _ ≤ (rate C * b^2)*(T*d) := mul_le_mul_of_nonneg_right hprice (by positivity)
    _ = _ := by
      rw [cost,ite_eq_left hn]
      change _ = A * rate C * W * d * R^2 / b
      dsimp [T]
      field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
