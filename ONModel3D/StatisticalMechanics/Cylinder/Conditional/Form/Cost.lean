module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Row
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Product
import Mathlib.Tactic

/-! First and mixed responses of the entire form to bounded local
readings of the sign orbit. The absolute coefficient rows control
every sum over the two sites of a term. -/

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

variable {B E : ℝ} {t : Finset T} {Y Z : (T → Spin N) → (T → ℤˣ) → ℝ}

omit [AddCommGroup T] in
theorem cov_sample (d : T → T → ℝ) (w : T → ℝ)
    (H : (T → Spin N) → ℝ) (σ : T → Spin N) (X : (T → ℤˣ) → ℝ) :
    cov H σ (sample d w σ) X = ∑ x, ∑ y, cov H σ (pair d w x y σ) X := by
  rw [sample_pairs,cov_add,cov_const,add_zero,cov_sum]
  exact sum_congr rfl fun _ _ => cov_sum H σ _ _ _

theorem bound_sample (hd : Regular d w) (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hy : Reading Y t B) (hB : 0 ≤ B) :
    Bound μ (fun σ => cov (action β p h) σ (sample d w σ) (Y σ)) (8 * B * pop p a t) := by
  let H := action (N := N) β p h
  let g x y (σ : T → Spin N) := cov H σ (pair d w x y σ) (Y σ)
  let u x := rect a (near p x) t
  let b x y := 2 * B * (size d w x y * (u x + u y))
  have hx (x y : T) : Bound μ (g x y) (b x y) := by
    have hs := size_nonneg d w x y
    refine (ha.bound_cov hb (pair_reading d w N p x y) hy hs hB).mono ?_
    exact (mul_le_mul_of_nonneg_left (ha.rect_union _ _ _)
      (by positivity : 0 ≤ 2 * (size d w x y * B))).trans_eq (by unfold b u; ring)
  simp_rw [cov_sample]
  refine (Bound.sum (s := univ) (a := fun x => ∑ y, b x y) (f := fun x σ => ∑ y, g x y σ)
    fun x _ => Bound.sum (a := b x) (f := g x) fun y _ => hx x y).mono ?_
  simp only [b, ← mul_sum]
  have hu : ∑ x, u x ≤ pop p a t := le_rfl
  exact (mul_le_mul_of_nonneg_left (row_pair (rows d w hd)
    (fun x => ha.rect_nonneg (near p x) t) hu) (by positivity : 0 ≤ 2 * B)).trans_eq (by ring)

theorem sample_near (hd : Regular d w) (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    {i : T} (hy : Reading Y (near p i) B) (hB : 0 ≤ B) :
    Bound μ (fun σ => cov (action β p h) σ (sample d w σ) (Y σ)) (8 * B * (49*K)) :=
  (bound_sample hd ha hb hy hB).mono
    (mul_le_mul_of_nonneg_left (ha.pop_near i) (by positivity))

theorem bound_mixed (d : T → T → ℝ) (w : T → ℝ) (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    {i j : T} (hy : Reading Y (near p i) B) (hz : Reading Z (near p j) E)
    (hB : 0 ≤ B) (hE : 0 ≤ E) :
    Bound μ (fun σ => third (action β p h) σ (sample d w σ) (Y σ) (Z σ))
      (6 * (B * E) * bridge (size d w) (wide p a) i j) := by
  let H := action (N := N) β p h
  let R := wide p a
  let g x y (σ : T → Spin N) := third H σ (pair d w x y σ) (Y σ) (Z σ)
  let b x y := 6 * (B * E) * (size d w x y * tree (two R i x y) (two R j x y) (R i j))
  have hx (x y : T) : Bound μ (g x y) (b x y) := by
    have hs := size_nonneg d w x y
    refine (ha.bound_third hb (pair_reading d w N p x y) hy hz hs hB hE).mono ?_
    have hr (k : T) : rect a (near p x ∪ near p y) (near p k) ≤ two R k x y := by
      rw [two, show R k x = R x k from (ha.wide p).symm k x,
        show R k y = R y k from (ha.wide p).symm k y]
      exact ha.rect_union _ _ _
    exact (mul_le_mul_of_nonneg_left (tree_mono (ha.rect_nonneg _ _) (ha.rect_nonneg _ _)
      (ha.rect_nonneg _ _) (hr i) (hr j) le_rfl)
      (by positivity : 0 ≤ 6 * (size d w x y * B * E))).trans_eq (by unfold b R wide; ring)
  have he (σ : T → Spin N) : third H σ (sample d w σ) (Y σ) (Z σ) = ∑ x, ∑ y, g x y σ := by
    rw [sample_pairs,third_add,third_const,add_zero,third_sum]
    exact sum_congr rfl fun _ _ => third_sum H σ _ _ _ _
  change Bound μ (fun σ => third H σ (sample d w σ) (Y σ) (Z σ)) _
  simp_rw [he]
  refine (Bound.sum (s := univ) (a := fun x => ∑ y, b x y) (f := fun x σ => ∑ y, g x y σ)
    fun x _ => Bound.sum (a := b x) (f := g x) fun y _ => hx x y).mono ?_
  simp only [b,← mul_sum,bridge,R,le_refl]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
