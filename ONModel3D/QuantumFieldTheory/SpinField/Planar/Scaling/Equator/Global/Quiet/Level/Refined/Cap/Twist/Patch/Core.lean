module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.End
import Mathlib.Tactic.Linarith

/-! The comparison core lies between the two nearby concentric
sweep stages. The independent choices of shoulder radii also leave
the two endpoint repairs disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch

open Set Metric Real
open scoped Pointwise
variable {α p q u w r d t σ R : ℝ} {U V : Set ℂ} {z y : ℂ}

local notation "e" => Fan.point α
local notation "x₀" => point e r σ
local notation "A" => Fan.before p q α V
local notation "B" => Fan.after p q α w U
local notation "b" => (1+t)

local notation "P" => (b • (A ∩ B))
local notation "S" => (b • A)
local notation "X" => (b • (B \ closure A))
local notation "Q" => Sweep.retained S e r d

namespace Scene

variable (h : Scene p q u α w r d t U V)
include h

theorem upper {E : Set ℂ} (hh : E ⊆ ball 0 q) : b • E ⊆ ball 0 b := by
  rintro _ ⟨y,hy,rfl⟩
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg h.pos.le]
  exact mul_lt_of_lt_one_right h.pos ((mem_ball_zero_iff.mp (hh hy)).trans_le h.outside)

theorem bounded : S ⊆ ball 0 (1+d) :=
  (h.upper (subset_union_left.trans h.toPanel.bounded)).trans (ball_subset_ball h.boost.2)

theorem core :
    Sweep.Core P Q X (Sweep.path e r d (t-4*u)) (Sweep.path e r d (t+4*u)) e r := by
  have ho := h.old.1.smul₀ h.pos.ne'
  have hs : S ⊆ ball 0 b := h.upper (subset_union_left.trans h.toPanel.bounded)
  have hx : X ⊆ ball 0 b :=
    h.upper (sdiff_subset.trans (subset_union_right.trans h.toPanel.bounded))
  have hb : b ≤ 1 + (t+4*u) := by linarith only [h.positive]
  refine Sweep.retained_core h.radius.1 h.duration.1.le ho (h.bounded.trans
    (ball_subset_ball (by linarith only [h.duration.2]))) ?_ ?_
    (hs.trans (ball_subset_ball hb)) ?_
  · intro z hz
    refine h.reserve (Sweep.path_inside _ _ _ h.duration.1.le hz) ?_
    rcases hz with hz|hz
    · linarith only [mem_ball_zero_iff.mp hz.1,h.time.1]
    exact mem_ball_zero_iff.mp hz.1
  · rintro _ ⟨⟨y,hy,rfl⟩,hz⟩
    exact ⟨y,⟨hy,h.inverse (mem_ball.mp hz).le,h.toStep.nested hy.2⟩,rfl⟩
  intro z hz
  exact .inr ⟨ball_subset_ball hb (hx hz),mem_ball.mpr
    (by linarith only [h.choose.lower,h.short,h.toStep.pos,h.near hz])⟩

theorem pair {p' q' : ℝ} (hp : p' ∈ Icc (1:ℝ) (1+d)) (hq : q' ∈ Icc (1:ℝ) (1+d)) :
    Disjoint (ball (p' • point e r 1) w) (ball (q' • point e r (-1)) (1000*d)) := by
  have ht := separated (Fan.unit α) h.radius
  let x := point e r 1
  let y := point e r (-1)
  have h₁ : dist (p' • x) x ≤ d := slide (unit (Fan.unit α) h.radius (by norm_num)) hp
  have h₂ : dist (q' • y) y ≤ d := slide (unit (Fan.unit α) h.radius (by norm_num)) hq
  change r ≤ dist x y at ht
  change Disjoint (ball (p' • x) w) (ball (q' • y) (1000*d))
  refine disjoint_left.mpr fun z hz hy => ?_
  linarith only [h₁,h₂,ht,h.choose.lower,h.short,h.toStep.pos,mem_ball.mp hz,mem_ball.mp hy,
    dist_triangle_left x y z,dist_triangle z (p' • x) x,dist_triangle z (q' • y) y]

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch
end
