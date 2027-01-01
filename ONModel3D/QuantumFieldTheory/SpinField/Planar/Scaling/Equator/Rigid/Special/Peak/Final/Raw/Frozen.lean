module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace the varying radial threshold of a differentiated gate
by a single reference threshold. Off the inner ball a bounded
multiplier is already a constant times a minor multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Critical NonGaussian Stress.Fixed
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped BoundedContinuousFunction ContDiff

variable {F : Frame} {w : Window} {P : Tile} {L : ℝ} {q : Point 2}
    {W : Point 2 → ℝ} {ε : ℝ}

open Final.Moment (Weight Minor depth)
open Equator.Quiet.Sphere

theorem freeze {d c : Point 2} {b : ℝ} {J K : Site → ℝ}
    (hB : 0 < B) (he : B*depth c ≤ 8*(b*depth d)) (hj : Weight F b d J)
    (hk : Minor F b d K) :
    ∃ H G : Site → ℝ, Weight F B c H ∧ Minor F B c G ∧
      ∀ z, J z + K z = 4096*(H z+G z) := by
  let D := B*depth c
  let T := b*depth d
  have hp : 0 < D := mul_pos hB (by unfold depth; positivity)
  change D ≤ 8*T at he
  have ht : 0 < T := by linarith only [hp,he]
  let H (z : Site) := if radius (F.position z) ≤ D/1024 then J z else 0
  have hH (z) : |H z| ≤ 1 := by
    unfold H
    split
    · exact hj.bound _
    simp
  have hm (z : Site) : |J z-H z| ≤ 2048*(‖F.position z‖/D) := by
    unfold H
    split
    · rw [sub_self,abs_zero]
      positivity
    next hh =>
      rw [sub_zero,← mul_div_assoc,le_div_iff₀ hp]
      have hr : radius (F.position z) ≤ 2 * ‖F.position z‖ := Collision.Ring.radius_le_two_norm _
      linarith only [mul_le_of_le_one_left hp.le (hj.bound z),hr,lt_of_not_ge hh]
  refine ⟨fun z => H z/4096,fun z => (J z-H z+K z)/4096,⟨?_,?_⟩,?_,?_⟩
  · intro z
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4096),div_le_iff₀ (by norm_num : (0:ℝ)<4096)]
    linarith only [hH z]
  · intro x y _ _ hxy
    unfold H
    rw [hxy]
    split
    next hh =>
      have hx : ‖F.position x‖ ≤ radius (F.position x) := Collision.norm_le_radius _
      have hy : ‖F.position y‖ ≤ radius (F.position y) := Collision.norm_le_radius _
      rw [hj.radial x y (by change ‖F.position x‖ ≤ T/100; linarith only [he,ht,hx,hxy,hh])
        (by change ‖F.position y‖ ≤ T/100; linarith only [he,ht,hy,hh]) hxy]
    rfl
  · intro z
    have hz : |K z| ≤ 8*(‖F.position z‖/D) := by
      refine (hk z).trans ((min_le_right ..).trans ?_)
      change ‖F.position z‖/T ≤ _
      rw [← mul_div_assoc,div_le_div_iff₀ ht hp]
      linarith only [mul_le_mul_of_nonneg_left he (norm_nonneg (F.position z))]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4096),le_min_iff,
      div_le_iff₀ (by norm_num : (0:ℝ)<4096),div_le_iff₀ (by norm_num : (0:ℝ)<4096)]
    have h := abs_add_le (J z-H z) (K z)
    constructor
    · linarith only [h,abs_sub (J z) (H z),hj.bound z,hH z,(hk z).trans (min_le_left ..)]
    change _ ≤ ‖F.position z‖/D*4096
    linarith only [h,hz,hm z,div_nonneg (norm_nonneg (F.position z)) hp.le]
  intro z
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
