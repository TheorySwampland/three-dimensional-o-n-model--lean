module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Cost
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Size
import Mathlib.Tactic

/-! When the conditional sign mean is differentiated, the result
multiplies the first derivative of the form. The product estimate
charges each covariance to its own pair of supports. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

variable {U V B : ℝ} {s t u : Finset T}
  {X Y Z : (T → Spin N) → (T → ℤˣ) → ℝ}

theorem bound_pair (hd : Regular d w) (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hx : Reading X s U) (hy : Reading Y t V) (hz : Reading Z u B)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B) :
    Bound μ (fun σ => cov (action β p h) σ (X σ) (Y σ) *
      cov (action β p h) σ (sample d w σ) (Z σ)) (16 * (U * V * B) * rect a s t * pop p a u) := by
  let H := action (N := N) β p h
  let g x y (σ : T → Spin N) := cov H σ (X σ) (Y σ) * cov H σ (pair d w x y σ) (Z σ)
  let z x := rect a (near p x) u
  let L := 4 * (U * V * B) * rect a s t
  have hL : 0 ≤ L := mul_nonneg (by positivity) (ha.rect_nonneg _ _)
  let b x y := L * (size d w x y * (z x + z y))
  have hxy (x y : T) : Bound μ (g x y) (b x y) := by
    have hs := size_nonneg d w x y
    have hr := ha.rect_nonneg s t
    refine (ha.bound_product hb hx hy (pair_reading d w N p x y) hz hU hV hs hB).mono ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha.rect_union _ _ _) hr)
      (by positivity : 0 ≤ 4 * (U * V * (size d w x y * B)))).trans_eq (by unfold b L z; ring)
  simp_rw [cov_sample,mul_sum]
  refine (Bound.sum (s := univ) (a := fun x => ∑ y, b x y) (f := fun x σ => ∑ y, g x y σ)
    fun x _ => Bound.sum (a := b x) (f := g x) fun y _ => hxy x y).mono ?_
  simp only [b,← mul_sum]
  have hu : ∑ x, z x ≤ pop p a u := le_rfl
  exact (mul_le_mul_of_nonneg_left (row_pair (rows d w hd)
    (fun x => ha.rect_nonneg (near p x) u) hu) hL).trans_eq (by unfold L; ring)

theorem bound_factor (hd : Regular d w) (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hh : |h| ≤ 1) (c : Fin N) (i j : T) :
    Bound μ (fun σ => cov (action β p h) σ (bit j) (score β p h c i σ) *
      derivative d w β p h c σ j)
      ((10 * scale β + 16 * scale β ^ 2 * (49*K)) * wide p a i j) := by
  let H := action (N := N) β p h
  have hs := scale_nonneg hb
  have hi := score_reading hb hh p c i
  have hj := score_reading hb hh p c j
  have hbit := bit_reading N p j
  have h₁ := (ha.bound_cov hb hbit hi zero_le_one hs).mul
    (continuous_mean (H := H) Sign.continuous_action (continuous_drift d w c j))
    (by norm_num : (0:ℝ) ≤ 5) (fun σ => mean_abs H σ (drift_le hd c j σ))
  have h₂ := bound_pair hd ha hb hbit hi hj zero_le_one hs hs
  simp_rw [mul_comm (mean H _ (drift d w c j _))] at h₁
  unfold derivative
  simp_rw [mul_add]
  refine (h₁.add h₂).mono ?_
  rw [ha.rect_comm (near p j) (near p i)]
  have hr := ha.rect_nonneg (near p i) (near p j)
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (ha.pop_near j)
    (by positivity))).trans_eq (by unfold wide; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
