module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Cut
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Shift
import Mathlib.Tactic

/-! Separable endpoint coordinates and first-order remainders at both ends of a chord. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Set
open scoped NNReal

variable {ι : Type*} {w d e : ι → ℝ → ℝ} {K H C : ℝ}
variable {u : (ι → ℝ) → ι → ℝ}

/-- `w` maps real axes to radius intervals. Its first and second derivatives
in the unbounded coordinates are `d` and `e`. -/
structure Chart (w d e : ι → ℝ → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  first : ∀ i t, HasDerivAt (w i) (d i t) t
  second : ∀ i t, HasDerivAt (d i) (e i t) t
  first_le : ∀ i t, |d i t| ≤ 1
  second_le : ∀ i t, |e i t| ≤ K

def coord (w : ι → ℝ → ℝ) (x : ι → ℝ) : ι → ℝ := fun i => w i (x i)

def velocity (w d : ι → ℝ → ℝ) (u : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => d i (x i) * u (coord w x) i

theorem velocity_neg (w d : ι → ℝ → ℝ) (u : (ι → ℝ) → ι → ℝ) :
    velocity w d (-u) = -velocity w d u := by
  ext x i
  simp [velocity]

namespace Chart

variable (h : Chart w d e K)

include h

theorem chord_le (i : ι) (x y : ℝ) : |w i x - w i y| ≤ |x - y| := by
  have hd (z : ℝ) (_ : z ∈ (univ : Set ℝ)) := (h.first i z).hasDerivWithinAt (s := univ)
  have hb (z : ℝ) (_ : z ∈ (univ : Set ℝ)) : ‖d i z‖ ≤ 1 := by
    simpa [Real.norm_eq_abs] using h.first_le i z
  simpa only [Real.norm_eq_abs, one_mul] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hb (mem_univ y) (mem_univ x)

theorem first_chord_le (i : ι) (x y : ℝ) : |d i x - d i y| ≤ K * |x - y| := by
  have hd (z : ℝ) (_ : z ∈ (univ : Set ℝ)) := (h.second i z).hasDerivWithinAt (s := univ)
  have hb (z : ℝ) (_ : z ∈ (univ : Set ℝ)) : ‖e i z‖ ≤ K := by
    simpa [Real.norm_eq_abs] using h.second_le i z
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hb (mem_univ y) (mem_univ x)

theorem taylor_le (i : ι) (x y : ℝ) :
    |(x - y) * d i x - (w i x - w i y)| ≤ K * (x - y) ^ 2 := by
  let f := fun t => t * d i x - w i t
  have hd (z : ℝ) (_ : z ∈ uIcc y x) : HasDerivWithinAt f (d i x - d i z) (uIcc y x) z := by
    simpa only [f, one_mul] using!
      (((hasDerivAt_id' z).mul_const (d i x)).sub (h.first i z)).hasDerivWithinAt (s := uIcc y x)
  have hb (z : ℝ) (hz : z ∈ uIcc y x) : ‖d i x - d i z‖ ≤ K * |x - y| := by
    rw [Real.norm_eq_abs]
    exact (h.first_chord_le i x z).trans
      (mul_le_mul_of_nonneg_left (abs_sub_right_of_mem_uIcc hz) h.nonneg)
  have hs := (convex_uIcc y x).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hs
  rwa [show (x - y) * d i x - (w i x - w i y) = f x - f y by unfold f; ring]

theorem abs_velocity_le (hu : ∀ x i, |u x i| ≤ H) (x : ι → ℝ) (i : ι) :
    |velocity w d u x i| ≤ H := by
  rw [velocity, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.first_le _ _)).trans (hu _ _)

private theorem chord_product_le (i : ι) (x y p q : ℝ) (hp : |p| ≤ H) (hq : |q| ≤ H) :
    (x - y) * (d i x * p - d i y * q) ≤
      (w i x - w i y) * (p - q) + 2 * K * H * ((x - y) * (x - y)) := by
  have h₁ := mul_le_mul (h.taylor_le i x y) hp (abs_nonneg _) (mul_nonneg h.nonneg (sq_nonneg _))
  have h₂ := mul_le_mul (h.taylor_le i y x) hq (abs_nonneg _) (mul_nonneg h.nonneg (sq_nonneg _))
  rw [← abs_mul] at h₁ h₂
  linarith only [(le_abs_self _).trans h₁, (le_abs_self _).trans h₂]

variable [Fintype ι]

theorem dist_coord_le (x y : ι → ℝ) : dist (coord w x) (coord w y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  refine le_trans ?_ (dist_le_pi_dist x y i)
  rw [Real.dist_eq, Real.dist_eq]
  exact h.chord_le i _ _

theorem dot_coord_sub_le (x y : ι → ℝ) :
    (coord w x - coord w y) ⬝ᵥ (coord w x - coord w y) ≤ (x - y) ⬝ᵥ (x - y) := by
  simp only [dotProduct, ← sq]
  exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (h.chord_le i _ _)

theorem upper_velocity (hu : UpperField u C) (hC : 0 ≤ C) (hb : ∀ x i, |u x i| ≤ H) :
    UpperField (velocity w d u) (C + 2 * K * H) := by
  intro x y
  rw [add_mul]
  refine le_trans ?_ (add_le_add_left ((hu (coord w x) (coord w y)).trans
    (mul_le_mul_of_nonneg_left (h.dot_coord_sub_le x y) hC)) _)
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h.chord_product_le i (x i) (y i) _ _ (hb _ i) (hb _ i)

theorem lipschitz_velocity {B : ℝ≥0} (hu : LipschitzWith B u)
    (hH : 0 ≤ H) (hb : ∀ x i, |u x i| ≤ H) :
    LipschitzWith (⟨K * H + B, add_nonneg (mul_nonneg h.nonneg hH) B.coe_nonneg⟩ : ℝ≥0)
      (velocity w d u) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have hK := h.nonneg
  change dist (velocity w d u x) (velocity w d u y) ≤ (K * H + B) * dist x y
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have hd : |d i (x i) - d i (y i)| ≤ K * dist x y := by
    refine (h.first_chord_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
    simpa [Real.dist_eq] using dist_le_pi_dist x y i
  have hv : |u (coord w x) i - u (coord w y) i| ≤ B * dist x y := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ i).trans ((hu.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (h.dist_coord_le x y) B.coe_nonneg))
  have h₁ := mul_le_mul hd (hb (coord w x) i) (abs_nonneg _) (mul_nonneg h.nonneg dist_nonneg)
  have h₂ := mul_le_mul (h.first_le i (y i)) hv (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h₁ h₂
  rw [Real.dist_eq, velocity, velocity]
  change _ ≤ (K * H + B) * dist x y
  refine (abs_le.mpr ⟨?_, ?_⟩)
  · linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1]
  · linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2]

end Chart

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
