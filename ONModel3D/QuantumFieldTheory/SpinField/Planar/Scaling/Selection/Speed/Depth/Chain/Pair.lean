module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual weighted child measurements have a reciprocal-square
bound at short distances. Distant pairs have an additional power of
the prediction radius. Both bounds retain the original squared error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Prediction (gap)
open Thermal.Exclusion.Wall.Prediction (Pin)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match

def sample (l : ℕ) (z : ℝ) (F : Observable) (i : Site) : Observable :=
  fun σ => z * F (StatisticalMechanics.shift (center 0 l i) σ)

def farFactor (H C : ℝ) := H^2 * (Stair.allowance C 2 * C^4)

def nearFactor (H C : ℝ) :=
  100^2 * (H * (Stair.allowance C 2 * C^2)) + 200^2 * farFactor H C

variable {ν : State} {α H C B z : ℝ} {l m u : ℕ} {F : Observable} {i j : Site}

theorem farFactor_nonneg (H C : ℝ) : 0 ≤ farFactor H C :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (Stair.allowance_nonneg _ _) (by positivity))

theorem nearFactor_nonneg (hH : 0 < H) (C : ℝ) : 0 ≤ nearFactor H C := by
  have := farFactor_nonneg H C
  have := Stair.allowance_nonneg C 2
  unfold nearFactor
  positivity

variable (h : Residual ν α l F B) (g : Growth ν α C) (hH : 0 < H) (hp : Pin H)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hz : |Stair.multiplier ν m l z| ≤ 2)
    (hi : i ∈ box m) (hj : j ∈ box m)
include h g hH hp hl hm hz hi hj

private theorem Residual.raw :
    |∫ σ, sample l z F i σ * sample l z F j σ
      ∂(freeCube (reference (combine m l))).toMeasure| ≤
      H * (Stair.allowance C 2 * C^2) * B^2 * (width m:ℝ)^2 := by
  let Y k := F ∘ StatisticalMechanics.shift (center 0 l k)
  let π := freeCube (reference (combine m l))
  have hc k : Continuous (Y k) := h.continuous.comp (continuous_shift _)
  have hd k (hk : k ∈ box m) :
      (∫ σ, Y k σ ^ 2 ∂π.toMeasure) ≤ (Real.sqrt (H*B^2))^2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact (child_square hH hp hm hk (.of_continuous h.continuous) h.localize).trans
      (mul_le_mul_of_nonneg_left h.square hH.le)
  have hb := pair_bound (hc i) (hc j) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (hd i hi) (hd j hj)
  rw [Real.mul_self_sqrt (by positivity)] at hb
  have hv := (Stair.multiplier_bound g hl hz).trans
    (scale_bound g (Stair.allowance_nonneg C 2) hl (width_pos m))
  simp only [sample,mul_mul_mul_comm z _ z,integral_const_mul,abs_mul,
    abs_of_nonneg (mul_self_nonneg z)]
  rw [← sq]
  exact (mul_le_mul hv hb (abs_nonneg _) ((sq_nonneg _).trans hv)).trans_eq (by ring)

theorem Residual.far (hu : 1 ≤ u) (hb : 100*u ≤ width m) (hd : 100*u ≤ gap i j) :
    |∫ σ, sample l z F i σ * sample l z F j σ
      ∂(freeCube (reference (combine m l))).toMeasure| ≤
      farFactor H C * B^2 * saving α (width m) u := by
  have he := h.pair hH hp hl hm hi hj hu hb hd
  have hf := price_square g hl hu hb hz
  simp only [sample,mul_mul_mul_comm z _ z,integral_const_mul,abs_mul,
    abs_of_nonneg (mul_self_nonneg z)]
  rw [← sq]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg z)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hf
    (show 0 ≤ H^2 * B^2 by positivity)).trans_eq ?_)
  · ring
  unfold farFactor
  ring

theorem Residual.near (hb : gap i j ≤ width m) :
    |∫ σ, sample l z F i σ * sample l z F j σ
      ∂(freeCube (reference (combine m l))).toMeasure| ≤
      nearFactor H C * B^2 * (width m:ℝ)^2 / (1+(gap i j:ℝ))^2 := by
  have hn := farFactor_nonneg H C
  have hv := Stair.allowance_nonneg C 2
  rw [le_div_iff₀ (by positivity)]
  rcases lt_or_ge (gap i j) 100 with h₀ | h₀
  · have hs : 1 + (gap i j:ℝ) ≤ 100 := by exact_mod_cast (by omega : 1 + gap i j ≤ 100)
    have hu := h.raw g hH hp hl hm hz hi hj
    refine (mul_le_mul hu (pow_le_pow_left₀ (by positivity) hs 2)
      (sq_nonneg _) ((abs_nonneg _).trans hu)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 100^2 * (H * (Stair.allowance C 2 * C^2)) ≤
        nearFactor H C from le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
      (sq_nonneg _))
    ring
  let k := gap i j / 100
  have hk : 1 ≤ k := by unfold k; omega
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hd : 100*k ≤ gap i j := by unfold k; omega
  have hs : 1 + (gap i j:ℝ) ≤ 200 * k := by
    exact_mod_cast (show 1 + gap i j ≤ 200*k by unfold k; omega)
  have hu := h.far g hH hp hl hm hz hi hj hk (hd.trans hb) hd
  have ht : saving α (width m) k ≤ ((width m:ℝ)/k)^2 := by
    have h₁ := Real.one_le_rpow (show (1:ℝ) ≤ k by exact_mod_cast hk) g.pos.le
    exact div_le_self (sq_nonneg _) (one_le_pow₀ h₁)
  have hu' := hu.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  refine (mul_le_mul hu' (pow_le_pow_left₀ (by positivity) hs 2)
    (sq_nonneg _) ((abs_nonneg _).trans hu')).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 200^2 * farFactor H C ≤ nearFactor H C from
      le_add_of_nonneg_left (by positivity)) (sq_nonneg _)) (sq_nonneg _))
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
