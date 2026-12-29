module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Cesaro
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A complete cutoff increment costs the magnetic gain divided
by the block width. Its two charges are measured on different
walls, with the same full-state magnetic multiplier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics LayerBridge.Surface
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Prediction (gap gap_cast gap_symm gap_triangle gap_le surround)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open StatisticalMechanics renaming move → translated

open Equator.Window.Ramp.Budget.Plan.Scale
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Selection.Observation.Estimate
open scoped Classical
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)

variable {ν : State} {α C H M z d W A : ℝ} {l m n : ℕ} {i : Site}
    {F G : Observable} {w : Site → ℝ}

theorem radius_price (g : Growth ν α C) (hl : 1 ≤ l)
    (hz : |Stair.multiplier ν m l z| ≤ 2) (hn : 199 ≤ n) (hnb : n < width m) :
    |z| * Single.price ν α l (wallRadius l n) * ((n:ℝ)+1) ≤
      Real.sqrt (rate C) * width m * factor α n := by
  have h₁ : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have h₂ : 0 < (((n+1)/100:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have he : Single.gain α l (wallRadius l n) = factor α n := by
    rw [Single.gain,factor,Single.gain,wallRadius,Nat.cast_mul,Nat.cast_one,
      max_eq_right (by omega)]
    congr 1
    field_simp
  have hb := far_price g hl hz hn hnb
  have ht : |z| * (leg ν (wallRadius l n) / leg ν l) * ((n:ℝ)+1) ≤
      Real.sqrt (rate C) * width m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_abs,mul_pow,Real.sq_sqrt (rate_nonneg C)]
    refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq ?_
    rw [mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  rw [Single.price,he,← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ht (factor_nonneg α n)

theorem far_band (hH : 0 < H) (hp : Pin H) (g : Growth ν α C)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hz : |Stair.multiplier ν m l z| ≤ 2)
    (hn : 199 ≤ n) (hnb : n < width m) (hi : i ∈ box m)
    (hf : Continuous F) (hf' : DependsOn F (box (wallRadius l n) : Set Site))
    (hd : 0 ≤ d)
    (hF : (∫ σ, |F σ| ∂(freeCube (wallRadius l n)).toMeasure) ≤
      d * Single.price ν α l (wallRadius l n))
    (hg : Continuous G) (hg' : DependsOn G (box l : Set Site)) (h₁ : ∀ σ, |G σ| ≤ 1)
    (hG : ∀ R, l ≤ R → prediction G R ≤ M * (leg ν R / leg ν l))
    (hW : 0 ≤ W) (hw : ∀ j ∈ shell m i n, |w j| ≤ (W/(width m:ℝ)^3)/((n:ℝ)+1))
    (hA : 0 ≤ A) (hcount : (∑ j ∈ shell m i n, ∑ k ∈ shell m i n,
      (((gap j k:ℝ)+1)^2)⁻¹) ≤ A*((n:ℝ)+1)^4) :
    |z| * (∫ σ, |cell l F i σ| * |∑ j ∈ shell m i n, w j * (z * cell l G j σ)|
      ∂(freeCube (combine m l)).toMeasure) ≤
      (H + pairRate C H M * A) * Real.sqrt (rate C) * W * d * factor α n / width m := by
  have ht := weighted_band hH hp g hl hm hz hn hnb hi hf hf' hF hg hg' h₁ hG
    (by positivity) hw hA hcount
  refine (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans ?_
  have hb : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  have hpr := pairRate_nonneg C M hH.le
  let B := (H + pairRate C H M * A)*W*d/(width m:ℝ)^2
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (radius_price g hl hz hn hnb) (by unfold B; positivity : 0 ≤ B)).trans_eq ?_)
  · unfold B
    field_simp
  unfold B
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
