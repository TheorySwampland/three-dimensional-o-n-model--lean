module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Down
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Chip
import Mathlib.Tactic.Linarith

/-! The cone meets the given cap in a tiny piece. Translation
towards the interior of the cap also moves away from the cone,
as needed for the reverse estimate in the smaller frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Metric Filter
open Strong.Hinge (arc arc_open)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology

structure Pin (a t s g : ℝ) : Prop where
  angle : |a| ≤ 11
  time : t ∈ short
  size : s ∈ Ioc (0:ℝ) (1/1000)
  pos : 0 < g
  tiny : 10000000*g ≤ s

namespace Pin

variable {a t s g : ℝ} {z : ℂ} (p : Pin a t s g)

include p

theorem margin : g < s := by linarith only [p.pos,p.tiny]

theorem bound (hz : z ∈ cone s g) : ‖z‖ ≤ 1/100 := by
  linarith only [mem_ball_zero_iff.mp hz.1,p.size.2]

theorem inner (hz : z ∈ arc (axis t) a ∩ cone s g) : ‖z‖ < 2*g :=
  cone_size hz.2 (level_side p.angle p.time (p.bound hz.2) (lower_iff.mp hz.1).le)

theorem room : ((arc (axis t) a ∩ ball 0 (2*s)) \ closure (cone s g)).Nonempty := by
  have h₀ : level a t 0 = 0 := by simp [level,spin]
  have hh := down_cross p.angle p.time (by norm_num : ‖(0:ℂ)‖ ≤ 1/100) h₀.ge
    (show s ∈ Ioc (0:ℝ) (1/100) from ⟨p.size.1,p.size.2.trans (by norm_num)⟩)
  refine ⟨down 0 s,⟨hh,?_⟩,?_⟩
  · rw [mem_ball,dist_comm,down_step _ p.size.1.le]
    linarith only [p.size.1]
  intro h
  have he := cone_closure h
  rw [down_re,down_im,Complex.zero_re,Complex.zero_im,abs_zero] at he
  linarith only [he,p.margin]

theorem shift :
    Push (arc (axis (t+π)) (-a) ∪ cone s g) (ball 0 s)
      ((arc (axis t) a ∩ ball 0 (2*s)) \ closure (cone s g)) := by
  refine ⟨-Complex.I,?_⟩
  have hu : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 s :=
    (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds p.size.1))
  filter_upwards [hu] with u hu z hz hn
  have hr := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz)
  have hd : 0 ≤ level a t z := le_of_not_gt fun h => hn (.inl (upper_iff.mpr h))
  have he : g ≤ |z.re| - z.im := le_of_not_gt fun h =>
    hn (.inr ⟨mem_ball_zero_iff.mpr (by linarith only [hr,p.size.1]),h⟩)
  have h := down_cross p.angle p.time (hr.trans (p.size.2.trans (by norm_num))) hd
    (show u ∈ Ioc (0:ℝ) (1/100) from ⟨hu.1,hu.2.le.trans (p.size.2.trans (by norm_num))⟩)
  refine ⟨⟨h,mem_ball_zero_iff.mpr ?_⟩,?_⟩
  · exact (down_norm z hu.1.le).trans_lt (by linarith only [hr,hu.2])
  intro hy
  have hh : |(down z u).re| - (down z u).im ≤ g := cone_closure hy
  rw [down_re,down_im] at hh
  linarith only [he,hh,hu.1]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

theorem chip (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ) :
    Chip (planeNet G.net) (arc (axis t) a) (arc (axis (t+π)) (-a))
      (ball 0 (2*s)) (ball 0 s) (cone s g) := by
  refine ⟨arc_open _ _,arc_open _ _,isOpen_ball,isOpen_ball,cone_open _ _,
    Refined.Cell.disk m 0 (mul_pos two_pos p.size.1),Refined.Cell.disk m 0 p.size.1,
    cone_rim m hr p.size.1 g,(axis t).score_rim m hr a 0,isBounded_ball,?_,?_,
    inter_subset_left,?_,ball_subset_ball (by linarith only [p.size.1]),p.room,p.shift⟩
  · exact Set.disjoint_left.mpr fun _ h h' => (lower_iff.mp h).not_ge (upper_iff.mp h').le
  · exact fun _ h => near_complement p.angle p.time (p.bound h.1) h.2
  exact fun _ hz => mem_ball_zero_iff.mpr ((p.inner hz).trans_le
    (by linarith only [p.tiny,p.pos]))

end Pin
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
