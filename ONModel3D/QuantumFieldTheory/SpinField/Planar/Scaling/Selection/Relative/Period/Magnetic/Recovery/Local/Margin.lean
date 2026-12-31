module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single aperture works for the empty cell and for the entirety
of the parent gap. Its scale lies on the prescribed period lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow Set
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v : ℝ} {n : ℕ}
    {L : Layout F u u n} {S : Set (Point 2)} {a : Spacing}

def core (v : ℝ) (L : Layout F u u n) :=
  cube v \ ⋃ i, Metric.ball (L.center i) ((L.scale i).val*v)

theorem core_iff {x : Point 2} : x ∈ core v L ↔
    ‖x‖ < v ∧ ∀ i, (L.scale i).val*v ≤ ‖x-L.center i‖ := by
  simp [core,mem_cube,Metric.mem_ball,dist_eq_norm]

theorem core_measurable (v : ℝ) (L : Layout F u u n) : MeasurableSet (core v L) :=
  measurableSet_ball.diff (MeasurableSet.iUnion fun _ => measurableSet_ball)

theorem core_finite (v : ℝ) (L : Layout F u u n) : volume (core v L) < ⊤ :=
  (measure_mono (show core v L ⊆ cube v from sdiff_subset)).trans_lt
    (measure_ball_lt_top)

structure Margin (F : Network.Flow.Frame κ) (q v u s : ℝ) (a : Spacing) : Prop where
  positive : 0 < q
  inner : q < v
  outer : v < u
  small : a.val ≤ 1
  period : ∃ p : ℤ, a.val = F.period^p
  boundary : a.val*q ≤ u-v
  gap : a.val*q ≤ s*(v-q)

variable {s : ℝ}

theorem exists_margin (F : Network.Flow.Frame κ) (hq : 0 < q) (h₁ : q < v) (h₂ : v < u) (hs : 0 < s) :
    ∃ a, Margin F q v u s a := by
  have hp : 0 < min (u-v) (s*(v-q)) :=
    lt_min (sub_pos.mpr h₂) (mul_pos hs (sub_pos.mpr h₁))
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hp hq) (inv_lt_one_of_one_lt₀ F.period_gt)
  have he := (lt_div_iff₀ hq).mp hk
  rw [inv_pow] at he
  refine ⟨⟨_,inv_pos.mpr (pow_pos F.period_pos k)⟩,hq,h₁,h₂,?_,⟨-(k:ℤ),?_⟩,
    he.le.trans (min_le_left _ _),he.le.trans (min_le_right _ _)⟩
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le)
  rw [zpow_neg,zpow_natCast]

theorem Margin.window (h : Margin F q v u s a) (L : Layout F u u n)
    (hs : ∀ i, s ≤ (L.scale i).val) : Gap L q (core v L) a := by
  refine ⟨(h.inner.trans h.outer).le,h.small,h.period,fun y hy => ?_,fun y hy i => ?_,
    core_measurable _ _,core_finite _ _⟩
  · linarith only [h.boundary,(core_iff.mp hy).1]
  linarith only [h.gap,mul_le_mul_of_nonneg_right (hs i) (sub_nonneg.mpr h.inner.le),
    (core_iff.mp hy).2 i]

def empty (F : Network.Flow.Frame κ) (u : ℝ) : Layout F u u 0 where
  center := Fin.elim0
  scale := Fin.elim0
  small := fun i => Fin.elim0 i
  period := fun i => Fin.elim0 i
  inside := fun i => Fin.elim0 i
  apart := fun i => Fin.elim0 i

theorem Margin.blank (h : Margin F q v u s a) : Gap (empty F u) q (cube v) a :=
  ⟨(h.inner.trans h.outer).le,h.small,h.period,fun _ hy =>
    by linarith only [h.boundary,mem_cube.mp hy],fun _ _ i => Fin.elim0 i,
    measurableSet_ball,measure_ball_lt_top⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
