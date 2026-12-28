module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Legal

/-! # The two coordinates of one free or pinned site -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open StatisticalMechanics MeasureTheory Function

variable {Ω : Finset Site}

namespace Sweep

abbrev value (S T : Finset Site) (p : Node Ω → ℝ) (u : Pattern 2 Ω) (x : Node Ω) : ℝ :=
  p x * angle S T u x

variable {S T : Finset Site} {x : Node Ω} {j : Fin 2}

def pair (S T : Finset Site) (p : Node Ω → ℝ) (x : Node Ω) (u : Pattern 2 Ω)
    (a b : ℝ) (y : Node Ω) : ℝ :=
  if y = x then p y * a else if y.2 = x.2 then p y * b else value S T p u y

theorem pair_continuous (S T : Finset Site) (p : Node Ω → ℝ) (x : Node Ω)
    (u : Pattern 2 Ω) : Continuous (uncurry (pair S T p x u)) := by
  refine continuous_pi fun y => ?_
  change Continuous (fun r : ℝ × ℝ => pair S T p x u r.1 r.2 y)
  unfold pair
  split
  · exact continuous_const.mul continuous_fst
  · split
    · exact continuous_const.mul continuous_snd
    · exact continuous_const

private theorem other (hj : x.1 ≠ j) {y : Node Ω} (h : y ≠ x) (hy : y.2 = x.2) :
    y.1 = j := by
  have hn : y.1 ≠ x.1 := fun he => h (Prod.ext he hy)
  omega

theorem horizontal (hx : x.2.val ∉ S ∪ T) (hj : x.1 ≠ j) (p : Node Ω → ℝ)
    (u : Pattern 2 Ω) (σ : Spin 2) (r : ℝ) :
    update (value S T p (update u x.2 σ)) x (p x * r) =
      pair S T p x u r |σ.val j| := by
  funext y
  by_cases h : y = x
  · subst y
    simp [pair]
  rw [update_of_ne h, pair, ite_eq_right h]
  by_cases hy : y.2 = x.2
  · simp [value, angle, hy, other hj h hy, hx]
  · simp [value, angle, hy]

theorem radial (hx : x.2.val ∉ S ∪ T) (hj : x.1 ≠ j) (p : Node Ω → ℝ)
    (u : Pattern 2 Ω) (σ : Spin 2) (t : ℝ) :
    value S T (shrink S T x t p) (update u x.2 σ) =
      pair S T p x u (t * |σ.val x.1|) (t * |σ.val j|) := by
  funext y
  by_cases h : y = x
  · subst y
    simp [value, angle, pair, shrink, hx]
    ring
  rw [pair, ite_eq_right h]
  by_cases hy : y.2 = x.2
  · simp [value, angle, hy, other hj h hy, hx, shrink]
    ring
  · simp [value, angle, hy, shrink, h]

theorem pinned (hx : x.2.val ∈ S ∪ T) (p : Node Ω → ℝ)
    (u : Pattern 2 Ω) (σ : Spin 2) (t : ℝ) :
    value S T (shrink S T x t p) (update u x.2 σ) =
      update (value S T p u) x (p x * t) := by
  funext y
  by_cases h : y = x
  · subst y
    simp [value, shrink, angle, hx, mul_comm]
  rw [update_of_ne h]
  by_cases hy : y.2 = x.2
  · simp [value, shrink, angle, hx, h, hy]
  · simp [value, shrink, angle, hy, h]

theorem fresh (hx : x.2.val ∈ S ∪ T) (p : Node Ω → ℝ)
    (u : Pattern 2 Ω) (σ : Spin 2) :
    value S T p (update u x.2 σ) = value S T p u := by
  funext y
  by_cases hy : y.2 = x.2
  · simp [value, angle, hx, hy]
  · simp [value, angle, hy]

end Sweep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
