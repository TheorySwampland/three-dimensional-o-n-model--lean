module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Group.Gram
import Mathlib.Tactic

/-! Passing the two-point comparison for the second harmonic to a cube
average. Its linear term costs the block variance of the transverse
coordinate. The squared term uses the dyadic Gram estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group

open MeasureTheory LeeYang PhaseDiagram Moderate
open Record (Regular continuous_site continuous_block integrable_continuous)
open Domination (block)

variable {N : ℕ+} {k : ℕ} {S : Set (Spin N → ℝ)} {F : Spin N → ℝ} {C r : ℝ}
  {μ : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure μ]
local notation "T" => DyadicTorus k
local notation "Ω" => (DyadicTorus k → Spin N)

private def cube {i : ℕ} (hi : i ≤ k+2) (x : T) :
    (Fin 3 → Fin (2 ^ i)) ↪ T :=
  ⟨fun v => x + Domination.cell k fun j => v j,
    (add_right_injective x).comp (Domination.cell_injective (Nat.pow_le_pow_right two_pos hi))⟩

private theorem card_cube {i : ℕ} (hi : i ≤ k+2) (x : T) :
    ((Finset.univ.map (cube hi x)).card : ℝ) = ((2 : ℝ)^i)^3 := by
  rw [Finset.card_map, Finset.card_univ, Domination.card_cube]
  push_cast
  rfl

private theorem smooth_sub {i : ℕ} (hi : i ≤ k+2) (x : T) (F : Spin N → ℝ) (m : ℝ) (ω : Ω) :
    smooth F i x ω - m = (((2:ℝ)^i)^3)⁻¹ *
      ∑ y ∈ Finset.univ.map (cube hi x), (F (ω y) - m) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_cube, mul_sub,
    ← mul_assoc _ _ m, inv_mul_cancel₀ (by positivity), one_mul,
    smooth, block, Finset.sum_map]
  push_cast
  rfl

/-- The kernel of the one-site reading about a fixed common mean. -/
def centered (μ : Measure Ω) (F : Spin N → ℝ) (m : ℝ) (x y : T) : ℝ :=
  ∫ ω, (F (ω x) - m) * (F (ω y) - m) ∂μ

private theorem block_sq {i : ℕ} (hi : i ≤ k+2) (x : T) (hF : Continuous F) (m : ℝ) :
    (∫ ω, (smooth F i x ω - m)^2 ∂μ) = (((2:ℝ)^i)^3)⁻¹ ^ 2 *
      ∑ y ∈ Finset.univ.map (cube hi x), ∑ z ∈ Finset.univ.map (cube hi x),
        centered μ F m y z := by
  have hu (y z : T) : Integrable (fun ω => (F (ω y) - m) * (F (ω z) - m)) μ :=
    integrable_continuous (((continuous_site hF y).sub continuous_const).mul
      ((continuous_site hF z).sub continuous_const))
  simp only [smooth_sub hi x F m, mul_pow]
  simp only [pow_two, Finset.sum_mul_sum]
  rw [integral_const_mul,
    integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun z _ => hu y z))]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun y _ =>
    integral_finsetSum _ (fun z _ => hu y z))

def squareCost (C : ℝ) :=
  48 * (720 * C * (1936 * C + 2)) + 2 * (1936 * C + 2)^2

theorem squareCost_nonneg (hC : 0 ≤ C) : 0 ≤ squareCost C := by
  unfold squareCost
  positivity

variable {W : Spin N → ℝ} {M A m : ℝ}

theorem block_centered_le (h : Regular μ S C r) (hC : 0 < C) (hW : W ∈ S)
    (h0 : ∀ x, (∫ ω, W (ω x) ∂μ) = 0) {i : ℕ} (hi : i ≤ k + 2)
    (hr : r ≤ 1 / (2 : ℝ) ^ i) (hF : Continuous F) (hA : 0 ≤ A)
    (he : ∀ x y, centered μ F m x y ≤ A *
      (M^2 * gram μ W 0 x y + gram μ W 0 x y ^ 2)) (x : T) :
    (∫ ω, (smooth F i x ω - m)^2 ∂μ) ≤
      A * (M^2 * ((1936 * C + 2) / (2:ℝ)^i) + squareCost C / ((2:ℝ)^i)^2) := by
  let s := Finset.univ.map (cube hi x)
  let q := (((2 : ℝ)^i)^3)⁻¹ ^ 2
  have hq : 0 ≤ q := sq_nonneg _
  have hv : q * (∑ y ∈ s, ∑ z ∈ s, gram μ W 0 y z) ≤ (1936 * C + 2) / (2:ℝ)^i := by
    have hb := block_sq (μ := μ) hi x (h.continuous W hW) 0
    simp only [sub_zero, centered] at hb
    simp only [gram, smooth_zero]
    exact hb.ge.trans (smooth_sq_le h hC hW h0 hi hr le_rfl x)
  have hu : q * (∑ y ∈ s, ∑ z ∈ s, gram μ W 0 y z ^ 2) ≤
      squareCost C / ((2:ℝ)^i)^2 := by
    refine (mul_le_mul_of_nonneg_left (sum_gram_le h hC hW h0 hi hr s (card_cube hi x))
      hq).trans_eq ?_
    change q * (squareCost C * ((2 : ℝ)^i)^4) = _
    unfold q
    field_simp
  rw [block_sq hi x hF]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => he y z) hq).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [mul_left_comm q A, mul_add q, mul_left_comm q (M^2)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) hu) hA

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group
end
