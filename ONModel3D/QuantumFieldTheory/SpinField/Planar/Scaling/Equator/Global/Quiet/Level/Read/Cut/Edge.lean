module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Radius
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Move the condition inward by less than the smallest slit
width. Points near the cut whose complement is still close must
lie near one of the marked points of the original boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut

open Set Metric

def depth (N : Set ℂ) (c : ℂ) (d : ℝ) (x : ℂ) := infDist x (N ∩ ball c d)ᶜ
def bed (N : Set ℂ) (c : ℂ) (d s : ℝ) := {x | s < depth N c d x}
def outer (c : ℂ) (d : ℝ) := (closedBall c d)ᶜ

variable {N : Set ℂ} {c x y z : ℂ} {d b s t : ℝ} {k : ℕ}

theorem continuous_depth (N : Set ℂ) (c : ℂ) (d : ℝ) : Continuous (depth N c d) :=
  continuous_infDist_pt _

theorem bed_open (N : Set ℂ) (c : ℂ) (d s : ℝ) : IsOpen (bed N c d s) :=
  isOpen_lt continuous_const (continuous_depth N c d)

theorem proper (N : Set ℂ) (c : ℂ) (d : ℝ) : N ∩ ball c d ≠ univ := by
  intro h
  apply (isBounded_ball.subset (show N ∩ ball c d ⊆ ball c d from inter_subset_right)).isCompact_closure.ne_univ
  rw [h,closure_univ]

theorem bed_zero (ho : IsOpen N) (c : ℂ) (d : ℝ) : bed N c d 0 = N ∩ ball c d := by
  ext x
  change 0 < infDist x (N ∩ ball c d)ᶜ ↔ _
  rw [← (ho.inter isOpen_ball).isClosed_compl.notMem_iff_infDist_pos
    (nonempty_compl.mpr (proper _ _ _)),mem_compl_iff,not_not]

theorem bed_subset (ho : IsOpen N) (hs : 0 ≤ s) : bed N c d s ⊆ N ∩ ball c d :=
  (show bed N c d s ⊆ bed N c d 0 from fun _ hx => hs.trans_lt hx).trans (bed_zero ho _ _).le

theorem bed_edge (ho : IsOpen N) (hs : 0 ≤ s) (hx : x ∈ bed N c d s) (hy : y ∉ bed N c d s) :
    ∃ z ∈ frontier (N ∩ ball c d), dist x z ≤ s + dist x y := by
  obtain ⟨z,hz,hd⟩ := exists_mem_frontier_infDist_compl_eq_dist
    (bed_subset ho hs hx) (proper N c d)
  refine ⟨z,hz,?_⟩
  rw [← hd]
  exact infDist_le_infDist_add_dist.trans
    (add_le_add (show depth N c d y ≤ s from le_of_not_gt hy) le_rfl)

namespace Chart

variable (g : Chart N c d b k)

def belt (t : ℝ) := {x | |dist x c - g.cross.radius| ≤ 22*g.r t x}

theorem transversal (hx : x ∈ g.belt t) (hz : z ∈ frontier (N ∩ ball c d))
    (h : dist x z ≤ 23*g.r t x) :
    ∃ p ∈ g.cross.points, dist x p ≤ (23+45*g.cross.C) * g.r t x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (show |dist x c - g.cross.radius| ≤ _ from hx)
  have hr : |dist z c - g.cross.radius| ≤ 45*g.r t x := by
    have he := dist_triangle z x c
    rw [dist_comm z x] at he
    exact abs_le.mpr ⟨by linarith only [h₁,h,dist_triangle x z c],
      by linarith only [h₂,h,he]⟩
  have hz' : z ∈ frontier N := by
    rcases frontier_inter_subset _ _ hz with hN|hB
    · exact hN.1
    have he := mem_sphere.mp (frontier_ball_subset_sphere hB.2)
    exfalso
    linarith only [g.size,g.cross.mid.2,he,(abs_le.mp hr).2,g.narrow t x]
  have hm : |dist z c - g.cross.radius| < g.cross.margin := by
    linarith only [g.cross.thin.1,g.margin,g.r_bound t x,hr]
  obtain ⟨p,hp,hd⟩ := g.cross.near z hz' hm
  exact ⟨p,hp,by linarith only [h,dist_triangle x z p,hd,
    mul_le_mul_of_nonneg_left hr g.cross.pos.le]⟩

theorem mid_gap (ht : 0 < t) (hd : t ≤ d) (hs : 0 < s) (hu : s ≤ b*t)
    (hN : x ∈ bed N c d s) (hx : x ∈ g.belt t) (he : x ∉ g.heads (2*t))
    (hy : y ∉ bed N c d s) : 22*g.r t x ≤ dist x y := by
  by_contra! hw
  have hl : s ≤ g.r t x := hu.trans (mul_le_mul_of_nonneg_left (g.span_low hd _) g.pos.le)
  obtain ⟨z,hz,h⟩ := bed_edge g.opened hs.le hN hy
  obtain ⟨p,hp,hh⟩ := g.transversal hx hz (by linarith only [h,hl,hw])
  apply he
  refine ⟨p,hp,?_⟩
  have h₁ : 0 < g.span t x := ht.trans_le (g.span_low hd _)
  have h₂ := mul_le_mul_of_nonneg_right g.slope h₁.le
  have h₃ := mul_pos g.cross.pos (g.r_pos ht hd x)
  unfold r at hh h₃
  linarith only [ht,hh,h₂,h₃,mul_pos g.pos h₁,g.span_near t x hp]

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut
end
