module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Triple
import Mathlib.Tactic

/-! Schur reduction of the zero-field pairing inequality at the ghost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}
variable (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i)

include hs hA hc

/-- Apply the zero-field inequality with source one at the ghost and zero elsewhere. -/
theorem ghost_form (x : I → ℝ) (v : Option I → ℝ) :
    mass A c x * (∑ i, ∑ j, v i * v j *
        (3 * Wick.four (ghost A c) i none j none (extend x))) ≤
      3 * (∑ i, v i * Wick.pair (ghost A c) i none (extend x)) ^ 2 := by
  let J := ghost A c
  let r := extend x
  let a : Option I → ℝ := Pi.single none 1
  have ha (i) : 0 ≤ a i := by
    cases i <;> simp [a]
  have h := Wick.partition_mul_crossing_le (ghost_symm hs c) (ghost_nonneg hA hc) ha v r
  rw [Wick.crossing_eq, Wick.average_quadratic, Finset.sum_comm (f := fun i j =>
    a i * v j * Wick.pair J i j r)] at h
  have h1 (i j) : (∑ k, ∑ l, a k * a l * Wick.four (ghost A c) i k j l r) =
      Wick.four (ghost A c) i none j none r := by
    simp [a, Fintype.sum_option]
  have h2 (i) : (∑ k, a k * v i * Wick.pair J k i r) = v i * Wick.pair J i none r := by
    simp [a, Fintype.sum_option, Wick.pair_comm none i]
  simp only [h1, h2] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_left_comm 3 (Wick.partition _ _), Finset.mul_sum _ _ (3 : ℝ)]
  refine congrArg (mass A c x * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem gram (x v : I → ℝ) :
    mass A c x * (∑ i, ∑ j, v i * v j * entry A c i j x) ≤
      (∑ i, v i * first A c i x) ^ 2 := by
  let z := mass A c x
  let b := ∑ i, v i * first A c i x
  let t := -b / z
  let w : Option I → ℝ := fun o => Option.casesOn o t v
  have h := ghost_form hs hA hc x w
  have e : (∑ i, w i * Wick.pair (ghost A c) i none (extend x)) = 0 := by
    rw [Fintype.sum_option, ghost_pair]
    change -b / z * z + b = 0
    rw [div_mul_cancel₀ _ (mass_pos _).ne', neg_add_cancel]
  rw [e, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  have h' := nonpos_of_mul_nonpos_right h (mass_pos _)
  have s : (∑ i, ∑ j, w i * w j * (3 * Wick.four (ghost A c) i none j none (extend x))) =
      t * t * z + t * b + (t * b + ∑ i, ∑ j, v i * v j * entry A c i j x) := by
    simp only [Fintype.sum_option, ghost_leg hs, ghost_leg_left hs, ghost_pair, Finset.sum_add_distrib]
    simp only [w, b, z, first, entry, Finset.mul_sum, mul_assoc, mul_left_comm]
  rw [s] at h'
  have ht : t * z = -b := div_mul_cancel₀ _ (mass_pos _).ne'
  change z * _ ≤ b ^ 2
  have hh := mul_le_mul_of_nonneg_left h' (mass_pos x (A := A) (c := c)).le
  change z * _ ≤ z * _ at hh
  nlinarith only [hh, congrArg (fun u => u ^ 2) ht, congrArg (fun u => b * u) ht]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
