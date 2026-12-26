module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Price

/-! Pointwise inputs for the sampling terms. Use the enlarged linear
or cubic prediction as the witness and leave both errors equal to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

variable {c d : Fin N} {H : Space N T → ℝ} {β h s t L p M C : ℝ}

theorem witness {x y : ℝ} (hL : 8 ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*x + L*y ≤ L*(x + y*L) := by
  linarith only [mul_nonneg (sub_nonneg.mpr (by linarith : 3 ≤ L)) hx,
    mul_nonneg (sub_nonneg.mpr (by linarith : 1 ≤ L)) (mul_nonneg (by linarith : 0 ≤ L) hy)]

variable {hab : a ≠ b}

namespace Model

variable (g : Model hab H h)
include g

theorem sample (ht : 0 < t) (hL : 8 ≤ L) (ω : T → Bool) (σ : Space N T) :
    Upper.Sample (data hab H t L ω σ) t L := by
  have h₀ : 0 ≤ L := by linarith
  have h₁ : 1 ≤ L := by linarith
  let S := chosen ω
  let y (i) := 3*mag hab H S i σ + L*t*1
  let z (i j) := 3*triple hab H S i j σ + L*t*kernel hab H S i j σ
  have hy (i) : 0 ≤ y i :=
    add_nonneg (mul_nonneg (by norm_num) (g.mag_nonneg i S σ)) (by positivity)
  have hz (i j) : 0 ≤ z i j :=
    add_nonneg (mul_nonneg (by norm_num) (g.triple_nonneg i j S σ))
      (mul_nonneg (by positivity) (g.kernel_nonneg i j S σ))
  refine ⟨fun i => Price.J_nonneg ht (g.harmonic_nonneg i S σ) (hy i),
    fun i j => Price.J_nonneg ht (g.plane_nonneg i j S σ) (hz i j),
    fun _ => le_rfl, fun _ _ => le_rfl, ?_, ?_⟩
  · intro i
    refine ⟨y i, hy i, ?_, ?_, ?_⟩
    · change y i ≤ L*(mag hab H S i σ + t*L) + 0
      simpa only [y, mul_one, add_zero] using witness hL (g.mag_nonneg i S σ) ht.le
    · exact (Price.mul_J_le ht (g.harmonic_nonneg i S σ) (hy i)).trans
        (le_mul_of_one_le_left (hy i) h₁)
    · rw [mul_comm]
      exact (Price.mul_J_le_sq ht (g.harmonic_nonneg i S σ) (hy i)).trans
        (le_mul_of_one_le_left (sq_nonneg _) h₁)
  · intro i j
    refine ⟨z i j, hz i j, ?_, ?_, Or.inl (Price.mul_J_le ht (g.plane_nonneg i j S σ) (hz i j))⟩
    · change z i j ≤ L*(triple hab H S i j σ + t*kernel hab H S i j σ*(L+0))
      simpa only [z, mul_assoc, add_zero] using witness hL (g.triple_nonneg i j S σ)
        (mul_nonneg ht.le (g.kernel_nonneg i j S σ))
    · rw [mul_comm]
      exact Price.mul_J_le_sq ht (g.plane_nonneg i j S σ) (hz i j)

theorem continuous_diag (ht : 0 < t) (hL : 8 ≤ L) (ω : T → Bool) (i : T) :
    Continuous fun σ => (data hab H t L ω σ).D i := by
  have hp : 0 ≤ L := by linarith
  exact Price.continuous_J ht (g.continuous_harmonic _ _)
    ((continuous_const.mul (g.continuous_mag _ _)).add continuous_const)
    (g.harmonic_nonneg i (chosen ω)) fun σ =>
      add_nonneg (mul_nonneg (by norm_num) (g.mag_nonneg _ _ _)) (by positivity)

theorem continuous_pair (ht : 0 < t) (hL : 8 ≤ L) (ω : T → Bool) (i j : T) :
    Continuous fun σ => (data hab H t L ω σ).R i j := by
  have hp : 0 ≤ L := by linarith
  exact Price.continuous_J ht (g.continuous_plane _ _ _)
    ((continuous_const.mul (g.continuous_triple _ _ _)).add
      (continuous_const.mul (g.continuous_kernel _ _ _)))
    (g.plane_nonneg i j (chosen ω)) fun σ =>
      add_nonneg (mul_nonneg (by norm_num) (g.triple_nonneg _ _ _ _))
        (mul_nonneg (by positivity) (g.kernel_nonneg _ _ _ _))

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
