module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Window.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Forward.Window
import Mathlib.Tactic.Linarith

/-! The full smoothing support of each piece fits in one lattice box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Metric
open QFTInfra.Foundation (Point)

namespace Test

variable {x p : Point 2} {g : Point 2 → ℝ}

open Critical StatisticalMechanics
open Equator.Quiet.Profile.Insertion (Frame Pricing PositiveSource)
open Source.Lattice (siteAt)

variable {B d : ℝ} {F : Frame} {P : Pricing F.ν B} {f : Point 2 → ℝ}

theorem positive (h : Test 1 x g) (hg : 0 ≤ g) (hb : 1 ≤ B) : PositiveSource g B := by
  have hc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) h.localized
  have ht : Continuous g := regular_continuous (K := 1) fun y z _ => by
    simpa only [one_mul,div_one] using h.smooth y z
  exact ⟨⟨ht.integrable_of_hasCompactSupport hc,hc⟩,fun y =>
    ⟨hg y,((le_abs_self _).trans (h.bounded y)).trans hb⟩⟩

theorem window (h : Test 1 x g) (hg : 0 ≤ g) (hn : Narrow g) (hr : F.Ready P d)
    (hb : 1 ≤ B) (hf : PositiveSource f B) : Source.Tail.Window F P f g (F.mass f) := by
  have hl : F.ρ ≤ 1/8 := by linarith only [hr.small,hr.room,hr.radius]
  refine ⟨hr.smooth,hf,h.positive hg hb,le_rfl,?_,by rw [one_mul]; exact one_le_exp hr.time,?_⟩
  · obtain ⟨p,hp⟩ := hn
    refine ⟨siteAt F p,fun y hy z hz => (F.moved_iff ..).mpr (le_trans ?_ (Nat.le_ceil _))⟩
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have he : exp (-F.t) ≤ F.ρ := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      exact hr.large
    have hj : dist (F.position (siteAt F p)) p ≤ exp (-F.t) := F.position_dist p
    rw [dist_comm] at hj
    linarith only [dist_triangle (F.position z) y p,
      dist_triangle (F.position z) p (F.position (siteAt F p)),hz,he,hj,hl,mem_closedBall.mp (hp hy)]
  apply (Nat.cast_le (α := ℝ)).mp
  have hu : (P.n:ℝ) ≤ P.size := Nat.cast_le.mpr ((le_max_right ..).trans (le_max_left ..))
  exact ((hu.trans hr.fine).trans (mul_le_mul_of_nonneg_right
    (show F.ρ ≤ 1 by linarith only [hl]) (exp_pos _).le)).trans (Nat.le_ceil _)

end Test

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
