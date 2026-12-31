module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Grid
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Bubble
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Wick
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Estimate the repeated-site terms in the two translated cubes.
The cost of fixing a smaller window depends on its relative size,
but is independent of the two centres and the lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Grid

open PhaseDiagram Direction Synchronous QuantumFieldTheory.SpinField NonGaussian
open NonGaussian.Threshold (axial)
open Decay.Tensor (corner)

variable {β a D : ℝ} {k R L : ℕ} {x z : Point}

private theorem ratio (hL : 1 ≤ L) (R : ℕ) :
    (R:ℝ)^3 ≤ (L:ℝ)^3 * number (R/L) := by
  rw [number, Pressure.box_card, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← mul_pow]
  refine Nat.cast_le.mpr (Nat.pow_le_pow_left ?_ _)
  have h := Nat.mod_add_div R L
  have ht := Nat.mod_lt R hL
  rw [mul_add, mul_one, mul_left_comm L]
  omega

variable [IsBoundaryPhase β]

private theorem translated (c d : Site) :
    (∑ t : Cube k, spinTwoPoint (XY.freeState β) (t.val + c - d)^2) ≤
      Bubble.mass β R + number k * axial (XY.freeState β) R ^ 2 := by
  classical
  let g : Cube k → Site := fun t => t.val + c - d
  have hi : Function.Injective g := fun _ _ h =>
    Subtype.ext (add_right_cancel (sub_left_inj.mp h))
  let A := Finset.univ.filter fun t => g t ∈ box R
  let f := fun x => spinTwoPoint (XY.freeState β) x ^ 2
  change (∑ t : Cube k, f (g t)) ≤ _
  rw [← Finset.sum_sdiff (Finset.subset_univ A), add_comm]
  refine add_le_add ?_ ?_
  · change (∑ t ∈ A, f (g t)) ≤ ∑ x ∈ box R, f x
    have hm : ∀ t ∈ A, g t ∈ box R := fun _ ht => (Finset.mem_filter.mp ht).2
    exact Finset.sum_le_sum_of_injOn g hi.injOn (Finset.image_subset_iff.mpr hm)
      (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  have hν := NonGaussian.Threshold.free_boundary (β := β)
  calc
    _ ≤ ∑ _ ∈ Finset.univ \ A, axial (XY.freeState β) R ^ 2 := by
      refine Finset.sum_le_sum fun t ht => pow_le_pow_left₀
        (NonGaussian.Threshold.twoPoint_nonneg hν (g t))
        (NonGaussian.Threshold.twoPoint_le_axial_of_notMem hν ?_) 2
      exact fun hx => (Finset.mem_sdiff.mp ht).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    _ ≤ ∑ _ : Cube k, axial (XY.freeState β) R ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe, number]

private theorem row (hL : 1 ≤ L) (hD : 0 < D)
    (hm : Bubble.mass β R ≤ D * Bubble.scale β R)
    (ha : a^2 = axial (XY.freeState β) R) (d : Site) :
    (∑ t : Label (R/L), spinTwoPoint (XY.freeState β) (support x z R t - d)^2) ≤
      2 * ((D * L^3 + 1) * number (R/L) * (a^2)^2) := by
  rw [Fintype.sum_sum_type, two_mul]
  have he : Bubble.mass β R + number (R/L) * axial (XY.freeState β) R ^ 2 ≤
      (D * L^3 + 1) * number (R/L) * (a^2)^2 := by
    rw [ha]
    refine (add_le_add_left hm _).trans ?_
    unfold Bubble.scale
    refine (add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (ratio hL R) (sq_nonneg _)) hD.le) _).trans_eq ?_
    ring
  exact add_le_add ((translated (corner R x) d).trans he) ((translated (corner R z) d).trans he)

theorem control (hg : AxialPower β) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R → ∀ a : ℝ, a^2 = axial (XY.freeState β) R →
      ∀ x z : Point, bubble β (support x z R) (weight (R/L) a) ≤ C := by
  obtain ⟨D,hD,hm⟩ := Bubble.bound hg
  refine ⟨4 * (D * L^3 + 1), by positivity, fun R hR a ha x z => ?_⟩
  have hp := number_pos (R/L)
  have hβ := NonGaussian.Threshold.beta_pos (β := β)
  have h : 0 < a^2 := ha.trans_gt (Bridge.Arm.spinTwoPoint_pos hβ _)
  have ha' : a ≠ 0 := (sq_pos_iff.mp h)
  let t := (number (R/L))⁻¹ / a^2
  let B := 2 * ((D * L^3 + 1) * number (R/L) * (a^2)^2)
  calc
    _ ≤ ∑ _ : Label (R/L), t * t * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [weight, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (row (x := x) (z := z) hL hD (hm R hR) ha _)
        (mul_self_nonneg t)
    _ = 4 * (D * L^3 + 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_add]
      change (number (R/L) + number (R/L)) * (t * t * B) = _
      unfold t B
      field_simp
      ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Grid
end
