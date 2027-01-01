module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Test
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A continuous unit test is zero on the boundary of its supporting
ball. It therefore belongs to the wider class even at the first
allowed radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

theorem Test.open_ball (h : Test 1 x g) :
    Function.support g ⊆ ball x 1 := by
  have hc : Continuous g := by
    have he : Unit.test 1 g = g := by funext y; simp [Unit.test]
    rw [← he]; exact h.continuous one_pos
  have ho : IsOpen (Function.support g) := isOpen_ne_fun hc continuous_const
  rw [← interior_closedBall x one_ne_zero]
  exact interior_maximal (by simpa only [one_smul] using h.localized) ho

theorem Test.wide (h : Test 1 x g) (hl : 1 ≤ L) (c : Point 2) : Wide L c x g := by
  have hx := depth_one x
  have hc := depth_one c
  have ht : depth x ≤ (depth x*L*depth c)^4 := by
    have hb := le_mul_of_one_le_right (depth_pos x).le hl
    have he := hb.trans (le_mul_of_one_le_right (zero_le_one.trans (hx.trans hb)) hc)
    exact he.trans (le_self_pow₀ (hx.trans he) (by decide))
  have hz (y : Point 2) (hy : 2*(depth x*L*depth c)^4 ≤ ‖y‖)
      (z : Point 2) (hd : dist z y ≤ 1) : g z = 0 := by
    by_contra hn
    have he : dist z x < 1 := h.open_ball hn
    have hv := norm_le_norm_sub_add y x
    rw [← dist_eq_norm] at hv
    rw [dist_comm] at hd
    have hw := dist_triangle y z x
    unfold depth at ht hx hy
    linarith only [hx,ht,hy,he,hv,hd,hw]
  have hi := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) h.localized
  refine ⟨hi,h.bounded,fun y z => by simpa only [div_one] using h.smooth y z,?_,?_⟩
  · intro y hy
    rw [hz y hy y (by simp)]
    exact rpow_nonneg (norm_nonneg _) _
  intro y hy z hd
  rw [hz y hy y (by simp),hz y hy z hd,sub_zero,abs_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
