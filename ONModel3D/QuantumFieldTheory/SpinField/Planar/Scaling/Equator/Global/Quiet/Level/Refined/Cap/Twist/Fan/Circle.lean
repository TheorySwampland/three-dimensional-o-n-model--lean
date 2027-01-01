module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! All circular supports of the clipping procedure, including the
unclipped first generation, are removable seams for the planar net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set Metric
open Refined.Transverse (Circles)

variable {k n j : ℕ} {p q u a w R : ℝ} {U V : Set ℂ}

theorem sweep_circles (t : ℝ) : Circles (frontier (sweep t)) := by
  have h₁ : Circles (frontier entry) := Circles.ball _ (sqrt_pos.mpr two_pos)
  have h₂ : Circles (frontier (exit t)) := Circles.ball _ (sqrt_pos.mpr two_pos)
  unfold sweep
  split
  · rw [frontier_empty]
    exact Circles.empty
  split
  · rw [frontier_univ]
    exact Circles.empty
  split
  · exact h₁.frontier_inter h₂
  exact h₁.frontier_union h₂

theorem Strip.core (h : Strip p q u) : 0 < p := by linarith only [h.inside,h.narrow]

theorem Strip.circles (h : Strip p q u) (t : ℝ) : Circles (frontier (region p q t)) :=
  (Circles.ball 0 h.core).frontier_union
    ((Circles.ball 0 (h.core.trans_le h.order)).frontier_inter (sweep_circles t))

theorem window_circles (hk : 0 < k) (hr : 0 < R) (n j : ℕ) :
    Circles (frontier (window k R n j)) :=
  Circles.ball _ (mul_pos hr (positive hk n))

theorem parent_circles (hk : 0 < k) (hr : 0 < R) (n j : ℕ) :
    Circles (frontier (parent (window k R) n j)) := by
  cases n with
  | zero =>
    rw [parent,frontier_univ]
    exact Circles.empty
  | succ n => exact window_circles hk hr n (j/2)

theorem parent_open (k : ℕ) (R : ℝ) (n j : ℕ) :
    IsOpen (parent (window k R) n j) := by
  cases n with
  | zero => exact isOpen_univ
  | succ n => exact isOpen_ball

/-- Regions and the actual three disjoint pieces of a cut. -/
structure Panel (p q u a w : ℝ) (U V : Set ℂ) : Prop extends Cut p q u a w U V where
  open₁ : IsOpen U
  open₂ : IsOpen V
  edge₁ : Circles (frontier U)
  edge₂ : Circles (frontier V)

theorem panel {N : ℕ} {c : ℝ} (h : Strip p q u) (hk : 0 < k) (hc : c ≤ 1/16)
    (hh : Height k N c u) (hn : n ≤ N) (hj : j < count k n) (hR : 128 ≤ R) :
    Panel p q u (angle k n j) (width k n) (window k R n j) (parent (window k R) n j) :=
  ⟨cut h hk hc hh hn hj hR,isOpen_ball,parent_open k R n j,
    window_circles hk (by linarith only [hR]) n j,parent_circles hk (by linarith only [hR]) n j⟩

namespace Panel

variable (h : Panel p q u a w U V)

include h

theorem old : IsOpen (before p q a V) ∧ Circles (frontier (before p q a V)) :=
  ⟨h.open₂.inter (opened p q _),h.edge₂.frontier_inter (h.toStrip.circles _)⟩

theorem new : IsOpen (after p q a w U) ∧ Circles (frontier (after p q a w U)) :=
  ⟨h.open₁.inter (opened p q _),h.edge₁.frontier_inter (h.toStrip.circles _)⟩

theorem bounded : before p q a V ∪ after p q a w U ⊆ ball (0:ℂ) q := by
  rw [h.toCut.whole]
  exact inter_subset_right.trans (outer h.order _)

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
