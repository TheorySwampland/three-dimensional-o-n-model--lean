module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Exact.Disk
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single family of nested open sets handles the two choices
of prefix and the two choices of window. The common interior also
contains a point of the smaller disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact

open Set Metric Real
open scoped Pointwise

variable {u w p q a b r t s : ℝ} {n j k N : ℕ} {e z : ℂ} {E F : Set ℂ}

open Refined.Transverse (Circles)

/-- Scaled copies of a moving clipping region. -/
structure Path (u q : ℝ) (f : ℝ → Set ℂ) : Prop where
  pos : 0 < q
  height : u ∈ Ioc (0:ℝ) (1/8)
  inside : q ≤ 1-u/4
  opened : ∀ t ∈ Ioo (1:ℝ) 2, IsOpen (f t)
  circles : ∀ t ∈ Ioo (1:ℝ) 2, Circles (frontier (f t))
  nonempty : ∀ t ∈ Ioo (1:ℝ) 2, (f t).Nonempty
  bound : ∀ t ∈ Ioo (1:ℝ) 2, f t ⊆ ball 0 q
  shrink : ∀ s ∈ Ioo (1:ℝ) 2, ∀ t ∈ Ioo (1:ℝ) 2, s < t →
    closure (scale u t • f t) ⊆ scale u s • f s

theorem constant (h : Fan.Strip p q u) (hl : q ≤ 1-u/4) (a : ℝ) :
    Path u q (fun _ => Fan.region p q a) := by
  refine ⟨h.core.trans_le h.order,⟨h.positive,h.narrow⟩,hl,fun _ _ => Fan.opened _ _ _,
    fun _ _ => h.circles _,fun _ _ => ⟨0,Fan.inner _ _ _ (mem_ball_self h.core)⟩,
    fun _ _ => Fan.outer h.order _,?_⟩
  intro s _ t ht hst
  exact region h a _ _ (positive ⟨h.positive,h.narrow⟩ ht) (decreasing h.positive hst)

theorem witness (h : Fan.Strip p q u) (ht : t ∈ Ioo (1:ℝ) 2)
    (hw : u ≤ Fan.width k n) (j : ℕ) (a : ℝ) :
    (Fan.window k (multiplier t) n j ∩ Fan.region p q a).Nonempty := by
  let e := Fan.point (Fan.angle k n j)
  have hh := h.positive
  refine ⟨(1-2*u) • e,mem_ball.mpr ?_,Fan.inner _ _ _ (mem_ball_zero_iff.mpr ?_)⟩
  · change dist ((1-2*u) • e) e < _
    have he := offset e (show 1-2*u < 1 by linarith only [hh])
    rw [one_smul,show ‖e‖ = 1 from Fan.unit _,mul_one] at he
    linarith only [he,hh,hw,mul_le_mul_of_nonneg_right (multiplier_range ht).1 (hh.le.trans hw)]
  rw [norm_smul,show ‖e‖ = 1 from Fan.unit _,mul_one,Real.norm_of_nonneg
    (by linarith only [h.narrow])]
  linarith only [h.inside,hh]

theorem clipped (h : Fan.Strip p q u) (hl : q ≤ 1-u/4) (hk : 0 < k)
    (hw : u ≤ Fan.width k n) (j : ℕ) (a : ℝ) :
    Path u q (fun t => Fan.window k (multiplier t) n j ∩ Fan.region p q a) := by
  have d := constant h hl a
  refine ⟨d.pos,d.height,d.inside,fun _ _ => isOpen_ball.inter (Fan.opened p q a),
    fun t ht => (Fan.window_circles hk
      (show 0 < multiplier t by linarith only [(multiplier_range ht).1]) n j).frontier_inter
      (h.circles a),fun _ ht => witness h ht hw j a,
    fun _ _ => inter_subset_right.trans (Fan.outer h.order a),?_⟩
  intro s hs t ht hst
  rw [smul_set_inter₀ (positive d.height ht).ne',smul_set_inter₀ (positive d.height hs).ne']
  exact subset_inter
    ((closure_mono inter_subset_left).trans (window d.height hs ht hst hw j))
    ((closure_mono inter_subset_right).trans (d.shrink s hs t ht hst))

theorem parent (h : Fan.Strip p q u) (hl : q ≤ 1-u/4) (hk : 0 < k)
    (hw : u ≤ Fan.width k n) (j : ℕ) (a : ℝ) :
    Path u q (fun t => Fan.parent (Fan.window k (multiplier t)) n j ∩ Fan.region p q a) := by
  cases n with
  | zero =>
    simp only [Fan.parent,univ_inter]
    exact constant h hl a
  | succ n =>
    rw [Fan.half] at hw
    exact clipped h hl hk (show u ≤ Fan.width k n by linarith only [hw,h.positive]) (j/2) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact
end
