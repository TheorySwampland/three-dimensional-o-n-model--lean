module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Absorb
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Lift
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Centered cubic distance and covers on the periodic physical graph.
Only the smallest ball must inject in the torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics PhaseDiagram Decay.Radial
open PhaseDiagram.Threshold (Side Cube project)
open Susceptibility.Kernel (lift lift_project lift_injective)

variable {P : Side} {r t L : ℕ} {y z : Cube P}

def radius (x : Cube P) := rad (lift x)

@[simp] theorem radius_zero : radius (0 : Cube P) = 0 := by simp [radius]

theorem radius_add (x y : Cube P) : radius (x+y) ≤ radius x + radius y :=
  rad_le_iff.mpr fun i => (ZMod.natAbs_valMinAbs_add_le (x i) (y i)).trans
    ((Int.natAbs_add_le _ _).trans
      (add_le_add (natAbs_le_rad (lift x) i) (natAbs_le_rad (lift y) i)))

@[simp] theorem radius_neg (x : Cube P) : radius (-x) = radius x := by
  simp only [radius,rad,lift,Pi.neg_apply,ZMod.natAbs_valMinAbs_neg]

theorem radius_swap (x y : Cube P) : radius (x-y) = radius (y-x) := by
  rw [← radius_neg,neg_sub]

theorem radius_tri (x y z : Cube P) : radius (x-z) ≤ radius (x-y) + radius (y-z) := by
  simpa only [sub_add_sub_cancel] using radius_add (x-y) (y-z)

def ball (r : ℕ) (z : Cube P) : Finset (Cube P) :=
  Finset.univ.filter fun y => radius (y-z) ≤ r

@[simp] theorem mem_ball : y ∈ ball r z ↔ radius (y-z) ≤ r := by simp [ball]

theorem near (h : y ∈ ball r z) : radius z ≤ radius y+r ∧ radius y ≤ radius z+r := by
  have he := mem_ball.mp h
  constructor
  · have ha := radius_add (z-y) y
    rw [sub_add_cancel, radius_swap, add_comm] at ha
    exact ha.trans (Nat.add_le_add_left he _)
  have ha := radius_add (y-z) z
  rw [sub_add_cancel, add_comm] at ha
  exact ha.trans (Nat.add_le_add_left he _)

theorem ball_upper (r : ℕ) (z : Cube P) : (ball r z).card ≤ (box r).card := by
  refine Finset.card_le_card_of_injOn (fun y => lift (y-z))
    (fun y hy => mem_box_iff.mpr (mem_ball.mp hy)) ?_
  exact fun _ _ _ _ he => sub_left_inj.mp (lift_injective P he)

theorem ball_lower (ht : 2*r < P.val) (z : Cube P) :
    (r:ℝ)^3 ≤ ((ball r z).card:ℝ) := by
  have he (u : Site) (hu : u ∈ box r) : lift (project P u) = u :=
    lift_project ((Nat.mul_le_mul_left _ (mem_box_iff.mp hu)).trans_lt ht)
  have hc : (box r).card ≤ (ball r z).card := by
    refine Finset.card_le_card_of_injOn (fun u => project P u + z) ?_ ?_
    · intro u hu
      change project P u + z ∈ ball r z
      rw [mem_ball, add_sub_cancel_right, radius, he u hu]
      exact mem_box_iff.mp hu
    intro u hu v hv h
    exact (he u hu).symm.trans ((congrArg lift (add_right_cancel h)).trans (he v hv))
  rw [Pressure.box_card] at hc
  exact_mod_cast (Nat.pow_le_pow_left (by omega : r ≤ 2*r+1) 3).trans hc

theorem ball_centers (r : ℕ) (y : Cube P) :
    (Finset.univ.filter fun z => y ∈ ball r z) = ball r y := by
  ext z
  rw [Finset.mem_filter,mem_ball,mem_ball,radius_swap]
  simp

theorem ball_close (ht : 1 ≤ t) (hr : r ≤ L*t) : Close (radius (P := P)) t L (ball r) := by
  intro y
  constructor
  · rw [ball_centers]
    refine le_trans ?_ (Stiffness.Compact.box_card_le L ht)
    refine Nat.cast_le.mpr ((ball_upper r y).trans (Finset.card_le_card ?_))
    exact fun _ h => mem_box_iff.mpr ((mem_box_iff.mp h).trans hr)
  exact fun _ hy => (near hy).1.trans (Nat.add_le_add_left hr _)

theorem cover (ht : 1 ≤ t) (hp : 2*t < P.val) (L : ℕ) :
    Cover (radius (P := P)) t (L+2) (ball t) (ball ((L+1)*t)) (ball ((L+2)*t)) where
  count y := by rw [ball_centers]; exact ball_lower hp y
  near _ _ hy := near hy
  inner := ball_close ht (Nat.mul_le_mul_right _ (Nat.le_succ _))
  outer := ball_close ht le_rfl
  span z y hy u hu := by
    have h₁ := mem_ball.mp hy
    have h₂ := mem_ball.mp hu
    rw [radius_swap] at h₂
    rw [mem_ball]
    refine (radius_tri _ y _).trans ((Nat.add_le_add h₂ h₁).trans_eq ?_)
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
end
