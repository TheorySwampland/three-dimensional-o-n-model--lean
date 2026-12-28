module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Rate
import Mathlib.Tactic.Ring

/-! Bound the marginal probabilities of all-failure histories by
testing only the last of the observed regions. The first-success
events inherit the corresponding bounds from their prefixes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open Shift (Pair Test)

def Crossings (a D : ℝ) : Prop :=
  ∀ (x : Site) (Λ : Finset Site) (r L : ℕ),
    1 ≤ r → r ≤ L → move x (box L) ⊆ Λ →
      Arm.loss Λ (move x (box L)) (move x (box r)) (move x (cubeWall L)) ≤
        D * ((r : ℝ) / L) ^ a ∧
      Arm.loss Λ (Λ \ move x (box (r - 1))) (Λ \ move x (box (L - 1)))
        (move x (cubeWall r)) ≤ D * ((r : ℝ) / L) ^ a

namespace Grid

variable (g : Grid) {a α D : ℝ} {i j : ℕ}

theorem left_mass (h : Crossings a D) (hD : 1 ≤ D) (ha : α ≤ a) (hi : i ≤ g.l+2) :
    mass g.law (g.left.live i) ≤ D * g.rate α ^ i := by
  cases i with
  | zero =>
    rw [Track.live,mass,Band.total,pow_zero,mul_one]
    exact hD
  | succ i =>
    have hu := (h g.x g.Λ g.r (g.radius (i+1)) g.start (g.start_le _) (g.radius_inside hi)).1
    exact (g.left.live_le g.Λ i).trans (hu.trans
      (mul_le_mul_of_nonneg_left (g.inner_ratio ha _) (zero_le_one.trans hD)))

theorem right_mass (h : Crossings a D) (hD : 1 ≤ D)
    (ha : α ≤ a) (ha₀ : 0 ≤ a) (hj : j ≤ g.l+2) :
    mass g.law (g.right.live j) ≤ D * g.rate α ^ j := by
  cases j with
  | zero =>
    rw [Track.live,mass,Band.total,pow_zero,mul_one]
    exact hD
  | succ j =>
    have hu := (h g.x g.Λ (g.reverse (j+1)) g.n
      (g.reverse_pos _) (g.reverse_le _) g.inside).2
    exact (g.right.live_le g.Λ j).trans (hu.trans
      (mul_le_mul_of_nonneg_left (g.outer_ratio ha ha₀ hj) (zero_le_one.trans hD)))

theorem product_mass {A B : Finset Site} {S : Finset (BondState A)} {T : Finset (BondState B)}
    (h : Crossings a D) (hD : 1 ≤ D) (ha : α ≤ a) (ha₀ : 0 ≤ a)
    (hij : i+j ≤ g.l)
    (hs : mass g.law S ≤ mass g.law (g.left.live i))
    (ht : mass g.law T ≤ mass g.law (g.right.live j)) :
    mass g.law S * mass g.law T ≤ D^2 * g.rate α ^ (i+j) := by
  have hl := hs.trans (g.left_mass h hD ha (by omega))
  have hr := ht.trans (g.right_mass h hD ha ha₀ (by omega))
  refine (mul_le_mul hl hr (mass_nonneg ..) ((mass_nonneg ..).trans hl)).trans_eq ?_
  rw [pow_add]
  ring

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
end
