module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Telescope
import Mathlib.Tactic.Linarith

/-! A parent increment and its clipping give the two arms of a
separated conditional charge. The actual common region and union are
the other two prefixes, with no change of reading scheme. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set Metric

variable {p q u a w R r : ℝ} {z y : ℂ} {V U : Set ℂ}

def before (p q a : ℝ) (V : Set ℂ) := V ∩ region p q a

def after (p q a w : ℝ) (U : Set ℂ) := U ∩ region p q (a+w)

/-- The pair of actual prefixes used by one clipping operation. -/
structure Cut (p q u a w : ℝ) (U V : Set ℂ) : Prop extends Step p q u a w where
  within : U ⊆ V
  buffer : closedBall (point a) (124*w) ⊆ U

namespace Cut

variable (h : Cut p q u a w U V)

include h

theorem common : before p q a V ∩ after p q a w U = U ∩ region p q a :=
  Set.Subset.antisymm (fun _ hz => ⟨hz.2.1,hz.1.2⟩)
    (fun _ hz => ⟨⟨h.within hz.1,hz.2⟩,hz.1,h.toStep.nested hz.2⟩)

theorem whole : before p q a V ∪ after p q a w U = V ∩ region p q (a+w) := by
  refine Subset.antisymm (union_subset (inter_subset_inter_right V h.toStep.nested)
    (inter_subset_inter_left _ h.within)) ?_
  intro z hz
  by_cases hy : z ∈ region p q a
  · exact .inl ⟨hz.1,hy⟩
  exact .inr ⟨h.buffer (mem_closedBall.mpr (by
    linarith only [h.toStep.segment ⟨hz.2,hy⟩,h.toStep.pos])),hz.2⟩

theorem near (hz : z ∈ after p q a w U \ closure (before p q a V)) :
    dist z (point a) ≤ 4*w :=
  h.toStep.segment ⟨hz.1.2,fun hy => hz.2 (subset_closure ⟨h.within hz.1.1,hy⟩)⟩

theorem far (hy : y ∈ before p q a V \ closure (after p q a w U)) :
    124*w < dist y (point a) :=
  lt_of_not_ge fun hl => hy.2 (subset_closure ⟨h.buffer (mem_closedBall.mpr hl),
    h.toStep.nested hy.1.2⟩)

theorem gap (hz : z ∈ after p q a w U \ closure (before p q a V))
    (hy : y ∈ before p q a V \ closure (after p q a w U)) :
    120*w < dist z y := by
  linarith only [h.near hz,h.far hy,dist_triangle y z (point a),dist_comm y z]

theorem four (f : Set ℂ → ℂ) :
    difference f (region p q a) (region p q (a+w)) U V =
      f (before p q a V) + f (after p q a w U) -
        f (before p q a V ∩ after p q a w U) - f (before p q a V ∪ after p q a w U) := by
  rw [h.common,h.whole,add_comm (f (before p q a V))]
  rfl

end Cut

theorem cut {k j n N : ℕ} {c : ℝ} (h : Strip p q u) (hk : 0 < k) (hc : c ≤ 1/16)
    (hh : Height k N c u) (hn : n ≤ N) (hj : j < count k n) (hR : 128 ≤ R) :
    Cut p q u (angle k n j) (width k n) (window k R n j) (parent (window k R) n j) :=
  ⟨at_level h hk hc hh hn hj,nested_window hk (by linarith only [hR]) n j,
    closedBall_subset_ball (mul_lt_mul_of_pos_right (by linarith only [hR]) (positive hk n))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
