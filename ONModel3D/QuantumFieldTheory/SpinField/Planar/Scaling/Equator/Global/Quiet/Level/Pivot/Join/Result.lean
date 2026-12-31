module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Join.Station
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Join the two shoulder stations while retaining the full
observation. At the outer scale all changes, including the
observation itself, remain in a quadratic strip above the floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join

open Set Metric Real Biarc
open Strong.Hinge (arc)
open Tent (chip outer)
open scoped RealInnerProductSpace

namespace Data

variable {f k i j : Frame} {a b h L t : ℝ} {Y : Set Space} {z : ℂ}
    (g : Data f k a b h L)
include g

theorem enclosed : f.disk (2*L) ⊆ ball 0 outer := by
  intro z hz
  refine Tent.small_chart f ?_
  rw [← g.base]
  exact lt_trans hz (by unfold outer; linarith only [g.size.2])

theorem large : f.disk Tent.arm ⊆ ball 0 outer := by
  intro z hz
  refine Tent.small_chart f ?_
  rw [← g.base]
  exact lt_trans hz (by norm_num [Tent.arm,outer])

theorem stations (v : View f k a b h Y) : ∃ i j, Stations f k a b h L Y i j := by
  have hp := g.size.1
  have ha : a ≠ 20 := by linarith only [(abs_le.mp g.roof.2).2]
  have hb : b ≠ 20 := by linarith only [(abs_le.mp g.floor.2).2]
  obtain ⟨i,hi⟩ := choose_forward g.roof_bound ha (y := 0-1*(L/32))
    (abs_le.mpr (by constructor <;> linarith only [hp])) g.size k
  obtain ⟨j,hj⟩ := choose_backward g.floor_bound hb (y := 0-(-1)*(L/32))
    (abs_le.mpr (by constructor <;> linarith only [hp])) g.size f
  have h₁ := near_of_choice hi g.same (g.tilt.trans (by linarith only [hp,g.height.2]))
    (g.tangent.trans (by linarith only [hp,g.height.2]))
  have h₂ := near_self hj
  refine ⟨i,j,?_,g.first v hi,g.last v hj,g.upright,?_,g.enclosed,?_,?_⟩
  · refine ⟨by unfold chip; positivity,by unfold chip; linarith only [hp],
      by unfold outer; linarith only [g.size.2],by norm_num [outer],?_,?_⟩
    · refine (norm_sub_le_norm_sub_add_norm_sub _ f.base _).trans ?_
      rw [norm_sub_rev f.base]
      linarith only [h₁.base,h₂.base,hp]
    have ht := h₁.tangent
    have hu := h₂.tangent
    rw [one_smul] at ht
    rw [neg_smul,one_smul] at hu
    have he : i.tangent+j.tangent =
        (i.tangent-f.tangent)+(j.tangent- -f.tangent) := by abel
    rw [he]
    exact (norm_add_le ..).trans (by linarith only [ht,hu,g.size.2])
  · intro z hz
    exact (norm_sub_le_norm_sub_add_norm_sub _ i.base _).trans_lt
      (by linarith only [h₁.base,hp,show ‖stereo z-i.base‖ < L from hz])
  · rw [← g.base]
    unfold outer
    linarith only [h₂.base,g.size.2]
  exact fun _ hz => (v.near _ hz).trans_lt (by linarith only [g.height.2,hp])

theorem display (v : View f k a b h Y) (ht : 10^16*L ≤ t)
    (hz : z ∈ ((stereo ⁻¹' (patch f k a b L).below) ∩ ball 0 outer) ∪ (stereo ⁻¹' Y))
    (hn : z ∉ arc f b) :
    z ∈ f.disk (t/1000000) ∧ -Tent.width L ≤ f.score b (stereo z) := by
  have hp := g.size.1
  have hh : f.score b (stereo z) ≤ 0 := le_of_not_gt hn
  rcases hz with hz|hz
  · have hu : ‖stereo z-f.base‖ ≤ 1/100 := by
      have hi := Strong.Chord.contract z 0
      rw [sub_zero,← axis_base 0] at hi
      rw [g.base]
      exact (hi.trans (mem_ball_zero_iff.mp hz.2).le).trans (by norm_num [outer])
    have hi : 0 < k.score a (stereo z) := (hz.1.resolve_left hn).1
    have hm : mixed f k a b (stereo z) := .inl ⟨hh,hi.le⟩
    have he : ¬(⟪f.tangent,stereo z⟫ ≤ -(10*L) ∨ 0 ≤ ⟪f.tangent,stereo z⟫) :=
      fun h => hn ((g.off (stereo_unit z) h).1.mp hz.1)
    have hx : |⟪f.tangent,stereo z⟫| ≤ 10*L := by
      have hi := lt_of_not_ge (not_or.mp he).1
      have hj := lt_of_not_ge (not_or.mp he).2
      exact abs_le.mpr ⟨hi.le,by linarith only [hj,hp]⟩
    have hd : ‖stereo z-f.base‖ ≤ 30*L :=
      by linarith only [(g.central (stereo_unit z) hu hm).1,hx]
    refine ⟨show ‖stereo z-f.base‖ < t/1000000 by linarith only [hd,ht,hp],?_⟩
    rw [f.score_chord b (stereo_unit z),Tent.width]
    linarith only [(abs_le.mp (g.normal_bound (stereo_unit z) hm)).2,
      mul_le_mul_of_nonneg_right (abs_le.mp g.floor.2).1 (sq_nonneg ‖stereo z-f.base‖),
      pow_le_pow_left₀ (norm_nonneg _) hd 2,mul_le_mul g.height.2 hd (norm_nonneg _)
        (by positivity),sq_nonneg L]
  refine ⟨show ‖stereo z-f.base‖ < t/1000000 by
    linarith only [v.near _ hz,g.height.2,ht,hp],?_⟩
  unfold Tent.width
  linarith only [(abs_le.mp (v.floor _ hz)).1,pow_le_pow_left₀ g.pos.le g.height.2 2,sq_nonneg L]

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join
end
