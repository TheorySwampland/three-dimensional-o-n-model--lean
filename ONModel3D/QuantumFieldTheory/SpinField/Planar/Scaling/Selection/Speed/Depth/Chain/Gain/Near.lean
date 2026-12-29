module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Cesaro
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At small cutoff scales the number of terms and the uniform size of
the local readings suffice to bound the weighted shell integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open MeasureTheory
open Equator.Window.Ramp.Budget.Plan.Scale
open Recovery.Layer.Match
open Selection.Observation.Estimate
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

theorem local_shell {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {ν : State} {α C z W d A : ℝ} {l m n : ℕ} {i : Site}
    (g : Growth ν α C) (hl : 1 ≤ l) (hz : |Stair.multiplier ν m l z| ≤ 2)
    (hn : n < 199) (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → ℝ) (Y : Site → Ω → ℝ)
    (w : Site → ℝ) (hf : Continuous F) (hy : ∀ j ∈ shell m i n, Continuous (Y j))
    (hd : (∫ σ, |F σ| ∂μ) ≤ d) (hY : ∀ j σ, |Y j σ| ≤ 1) (hW : 0 ≤ W)
    (hw : ∀ j ∈ shell m i n, |w j| ≤ (W/(width m:ℝ)^3)/((n:ℝ)+1))
    (hA : ((shell m i n).card:ℝ) ≤ A*((n:ℝ)+1)^3) :
    |z| * (∫ σ, |F σ| * |∑ j ∈ shell m i n, w j * (z * Y j σ)| ∂μ) ≤
      A * rate C * W * d * factor α n / width m := by
  let S := shell m i n
  let R : ℝ := (n:ℝ)+1
  let b : ℝ := width m
  let K := (W/b^3)/R
  let B := A*R^3*(K*|z|)
  have hR : 0 < R := by dsimp [R]; positivity
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA₀ : 0 ≤ A :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg (α := ℝ) S.card).trans hA) (pow_pos hR 3)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hd₀ : 0 ≤ d := (integral_nonneg fun σ => abs_nonneg (F σ)).trans hd
  have hsum (σ : Ω) : |∑ j ∈ S, w j * (z * Y j σ)| ≤ B := by
    calc
      _ ≤ ∑ j ∈ S, |w j * (z * Y j σ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, K*|z| := by
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [abs_mul]
        exact (mul_le_mul (hw j hj)
          (mul_le_of_le_one_right (abs_nonneg z) (hY j σ)) (by positivity) hK)
      _ = (S.card:ℝ)*(K*|z|) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ B := mul_le_mul_of_nonneg_right hA (mul_nonneg hK (abs_nonneg z))
  have hc : Continuous (fun σ => ∑ j ∈ S, w j * (z * Y j σ)) :=
    continuous_finsetSum S fun j hj => continuous_const.mul (continuous_const.mul (hy j hj))
  have hI : (∫ σ, |F σ| * |∑ j ∈ S, w j * (z * Y j σ)| ∂μ) ≤ B*d := by
    calc
      _ ≤ ∫ σ, B * |F σ| ∂μ := by
        refine integral_mono
          ((hf.abs.mul hc.abs).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((continuous_const.mul hf.abs).integrable_of_hasCompactSupport (.of_compactSpace _))
          fun σ => ?_
        exact (mul_le_mul_of_nonneg_left (hsum σ) (abs_nonneg _)).trans_eq (mul_comm _ _)
      _ = B * (∫ σ, |F σ| ∂μ) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hB
  have hfactor : factor α n = 1 := by
    have hn' : max 1 ((n+1)/100) = 1 := max_eq_left (by omega)
    simp [factor,hn',Single.gain]
  calc
    _ ≤ |z| * (B*d) := mul_le_mul_of_nonneg_left hI (abs_nonneg z)
    _ = z^2 * (A*R^3*K*d) := by dsimp [B]; rw [← sq_abs z]; ring
    _ ≤ (rate C * b^2 * (R^2)⁻¹) * (A*R^3*K*d) :=
      mul_le_mul_of_nonneg_right (near_price g hl hz hn) (by positivity)
    _ = _ := by
      rw [hfactor,mul_one]
      change _ = A * rate C * W * d / b
      dsimp [K]
      field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
