module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Forward
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Budget
import Mathlib.Tactic

/-! Summing the fourth-moment estimate from a cube of arbitrary side length to the volume average. -/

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

theorem gap_budget (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (a : Fin N) (h : ℝ) (c : Fin N) (hk : 0 < k) (hl : k ≤ L.val) :
    gap (Activation.fieldLaw β (prismMap (r*L.val) L.val) a h) c
      ((cube k).image (prismMap (r*L.val) L.val)) ≤
        3 * factor β * budget r L.val k 0 := by
  let p := prismMap (r*L.val) L.val
  let ρ := Activation.fieldLaw β p a h
  have hn : L.val ≤ r * L.val := Nat.le_mul_of_pos_left _ hr
  have hρ : StationaryPeriod ρ := Activation.stationary_fieldLaw _ _ _ _
  have hC := factor_pos β
  induction eq : L.val - k using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    let B := (cube k).image p
    let u := √(((k : ℝ)^3)⁻¹)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hB : B.Nonempty := (cube_nonempty hk).image _
    have hstep (j : Fin 3) : travel ρ c B (step p j) ≤ factor β * u := by
      have hc := gradient hβ (hL.mul_left r) hL a h c j hB
      have hcard : B.card = k^3 := (card_image_of_injOn (cube_inj hn hl)).trans (cube_card _)
      rw [hcard, Nat.cast_pow] at hc
      exact hc
    by_cases h2 : 2 * k ≤ L.val
    · have hj := ih (L.val - 2*k) (by omega) (k := 2*k) (by omega) h2 rfl
      have hd : gap ρ c B ≤ 3 * k * (factor β * u) +
          gap ρ c ((cube (2*k)).image p) :=
        gap_add (cube_nonempty (by decide : 0 < 2)) (fun i => p (k • i))
          (block_double (cube_inj hn hl) (cube_inj hn h2))
          (forward_corner hρ (mul_nonneg hC.le hu) hstep k)
      refine (hd.trans (add_le_add le_rfl hj)).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have hq := next_budget (l := L.val) (f := 0) (Nat.cast_nonneg r) hk'
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq
        (by positivity : 0 ≤ 3 * factor β))
      unfold u
      ring
    · have hd := gap_le hB (forward_all hρ (mul_nonneg hC.le hu) hstep hn)
      have hq := last_budget (Nat.cast_nonneg r) hk' (by exact_mod_cast hl : (k : ℝ) ≤ L.val)
        (by exact_mod_cast (lt_of_not_ge h2).le) (le_refl (0:ℝ))
      refine hd.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq
        (by positivity : 0 ≤ 3 * factor β)))
      rw [Nat.cast_mul]
      unfold u
      ring

def coefficient (β : ℝ) (r : ℕ) := 3 * factor β * (4 + 2 * r)

theorem coefficient_pos (β : ℝ) (r : ℕ) : 0 < coefficient β r := by
  have := factor_pos β
  unfold coefficient
  positivity

theorem gap_bound (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (a : Fin N) (h : ℝ) (c : Fin N) (hk : 0 < k) (hl : k ≤ L.val) :
    gap (Activation.fieldLaw β (prismMap (r*L.val) L.val) a h) c
      ((cube k).image (prismMap (r*L.val) L.val)) ≤ coefficient β r / √k := by
  refine (gap_budget hβ hr hL a h c hk hl).trans_eq ?_
  rw [budget, mul_zero, add_zero, ← mul_div_assoc, coefficient]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
