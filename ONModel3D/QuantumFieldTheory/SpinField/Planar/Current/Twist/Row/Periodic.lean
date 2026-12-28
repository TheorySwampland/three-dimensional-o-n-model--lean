module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Torus

/-! Apply radial crossing to the actual positive-field torus. Every
edge has centered distance one, including those crossing a seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open NonGaussian StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (level mean_level)
open Current.Field (rotor rotor_spin)
open Susceptibility.Average (Rotor)
open Stiffness.Slab (torusKernel)

variable {P : Side} {h C δ : ℝ} {t L : ℕ}

theorem jump_radius (hh : 0 ≤ h) (x y : Cube P) (hj : (rotor P hh).base.jump x y ≠ 0) :
    radius (y-x) ≤ 1 := by
  by_contra hn
  refine hj (Finset.sum_eq_zero fun d _ => ite_eq_right (fun he => ?_))
  obtain ⟨rfl,rfl⟩ := he
  rcases d with ⟨⟨u,i⟩,b⟩
  have hu : radius (project P (Infrared.step i)) ≤ 1 := by
    rw [radius, Susceptibility.Kernel.lift_project, Decay.Radial.rad_step]
    rw [Decay.Radial.rad_step]
    exact lt_of_lt_of_le (by norm_num : 2*1 < 4) P.property.2
  apply hn
  cases b
  · change radius (u + project P (Infrared.step i) - u) ≤ 1
    rwa [add_sub_cancel_left]
  · change radius (u - (u + project P (Infrared.step i))) ≤ 1
    rwa [radius_swap,add_sub_cancel_left]

theorem neighbor (P : Side) (hh : 0 ≤ h) : Neighbor (rotor P hh) radius := by
  intro x y hj
  exact (near (r := 1) (y := y) (z := x) (mem_ball.mpr (jump_radius hh x y hj))).2

theorem magnet_one (P : Side) (hh : 0 ≤ h) (x : Cube P) :
    (rotor P hh).moment x 1 = level (N := 2) betaChi (project P) 0 h := by
  rw [Rotor.moment_one,rotor_spin]
  exact mean_level _ _ _ _ _

def localBound (P : Side) (hh : 0 ≤ h) (t L : ℕ) (C δ : ℝ) : Prop :=
  let R := rotor P hh
  ∀ z : Cube P, hit R (ball t z) 0 ≤
    (∑ y ∈ ball ((L+1)*t) z, due R 0 C y) + δ * hit R (ball ((L+1)*t) z) 0

def term (P : Side) (h a : ℝ) (z : Cube P) : ℝ :=
  torusKernel (N := 2) 0 1 betaChi h (project P) z * weight a (radius z)

theorem periodic_bound (hh : 0 ≤ h) (ht : 1 ≤ t) (hp : 2*t < P.val)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hb : δ * cost (L+2) ≤ 1/2)
    (hl : localBound P hh t L C δ) :
    h * (∑ z, term P h (rate (L+2) C / t) z) ≤
      3 * level (N := 2) betaChi (project P) 0 h := by
  have hu := (cover ht hp L).bound (neighbor P hh) ht radius_zero hC hδ hb hl
  rw [Rotor.M_eq, Pi.one_apply, Real.sqrt_one, one_mul, Rotor.weaken_one, magnet_one,
    mul_left_comm 3] at hu
  apply le_of_mul_le_mul_left _ ((rotor P hh).Z_pos 1)
  refine le_trans (le_of_eq ?_) hu
  rw [bill, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [endpoint_one, term]
  change _ = _ * (_ * (h * torusKernel (N := 2) 0 1 betaChi h (project P) z))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
end
