module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Box
import Mathlib.Tactic

/-! The averaging estimate in the unnormalized convention for fourth moments of a box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open Cylinder.Periodic (T)
open Typical (cube cube_inj cube_card cube_nonempty block_double budget next_budget last_budget)
open PhaseDiagram.Periodic (blockMean continuous_blockMean)

variable {N L : ℕ+} {β h : ℝ} {r k : ℕ} [NeZero r]

theorem spread_bound (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (a : Fin N) (h : ℝ) (c : Fin N) (hk : 0 < k) (hl : k ≤ L.val)
    (i : T (r*L.val) L) :
    (∫ σ, spread c (box (prismMap (r*L.val) L.val) i k) σ ^ 4
      ∂(Activation.fieldLaw β (prismMap (r*L.val) L.val) a h).toMeasure) ≤
        coefficient β r ^ 4 * k ^ 10 := by
  let p := prismMap (r*L.val) L.val
  let B := (cube k).image p
  let ρ := Activation.fieldLaw β p a h
  have hρ : StationaryPeriod ρ := Activation.stationary_fieldLaw _ _ _ _
  have hB : B.Nonempty := (cube_nonempty hk).image _
  have hcard : B.card = k ^ 3 :=
    (card_image_of_injOn (cube_inj (Nat.le_mul_of_pos_left _ hr) hl)).trans (cube_card _)
  have hn : lpNorm (spread c (box p i k)) 4 ρ.toMeasure ≤
      (k : ℝ)^3 * (coefficient β r / √k) := by
    rw [show spread c (box p i k) = (fun σ => spread c B (torusShift i σ))
      from funext (spread_box p i k c), stationary hρ i (continuous_spread c B),
      spread_norm c hB, hcard, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (gap_bound hβ hr hL a h c hk hl) (by positivity)
  rw [← fourth _ (continuous_spread _ _)]
  refine (pow_le_pow_left₀ lpNorm_nonneg hn 4).trans_eq ?_
  have hkp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs : (√(k : ℝ))^4 = (k : ℝ)^2 := by
    rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hkp.le]
  rw [mul_pow, div_pow, hs]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
