module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
import Mathlib.Tactic.Ring

/-! The two nested observation regions move in opposite directions
along an integer geometric progression. Each rectangle visited by
the stopping argument retains at least one unobserved scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open Shift (Pair Test)

structure Grid where
  x : Site
  Λ : Finset Site
  r : ℕ
  n : ℕ
  l : ℕ
  m : ℕ
  start : 1 ≤ r
  step : 1 ≤ m
  length : r*m^(l+2) ≤ n
  inside : move x (box n) ⊆ Λ

namespace Grid

variable (g : Grid)

def radius (i : ℕ) := g.r*g.m^i
def reverse (j : ℕ) := g.radius (g.l+2-j)
def core := move g.x (box g.r)
def shell := g.Λ \ move g.x (box (g.n-1))
def law := XY.freeLaw betaChi g.Λ

theorem monotone : Monotone g.radius :=
  fun _ _ hij => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right g.step hij)

theorem start_le (i : ℕ) : g.r ≤ g.radius i :=
  (show g.radius 0 = g.r by simp [radius]).symm.le.trans (g.monotone (Nat.zero_le _))

theorem radius_le {i : ℕ} (hi : i ≤ g.l+2) : g.radius i ≤ g.n :=
  (g.monotone hi).trans g.length

theorem reverse_le (j : ℕ) : g.reverse j ≤ g.n := g.radius_le (Nat.sub_le ..)

theorem reverse_pos (j : ℕ) : 1 ≤ g.reverse j := g.start.trans (g.start_le _)

theorem radius_inside {i : ℕ} (hi : i ≤ g.l+2) : move g.x (box (g.radius i)) ⊆ g.Λ :=
  Finset.Subset.trans (Finset.map_subset_map.mpr (Band.Bridge.box_mono (g.radius_le hi))) g.inside

def left : Track g.core where
  domain i := move g.x (box (g.radius i))
  wall i := move g.x (cubeWall (g.radius i))
  nested i := Finset.map_subset_map.mpr (Band.Bridge.box_mono (g.monotone (Nat.le_succ i)))

def right : Track g.shell where
  domain j := g.Λ \ move g.x (box (g.reverse j - 1))
  wall j := move g.x (cubeWall (g.reverse j))
  nested j := by
    have h : g.reverse (j+1) ≤ g.reverse j := g.monotone (by omega)
    have he : move g.x (box (g.reverse (j+1)-1)) ⊆ move g.x (box (g.reverse j - 1)) :=
      Finset.map_subset_map.mpr (Band.Bridge.box_mono (Nat.sub_le_sub_right h _))
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
      fun hs => (Finset.mem_sdiff.mp hy).2 (he hs)⟩

theorem separated {i j K : ℕ} (hm : K ≤ g.m) (hs : i+j ≤ g.l+1) :
    K * g.radius i ≤ g.reverse j := by
  have he : g.m * g.radius i = g.radius (i+1) := by
    rw [radius,radius,pow_succ]
    ring
  exact (Nat.mul_le_mul_right _ hm).trans (he.le.trans (g.monotone (by omega)))

theorem comparison {γ C : ℝ} {i j K : ℕ} (h : Contract γ C K)
    (hm : K ≤ g.m) (hs : i+j ≤ g.l+1)
    (u : BondState (g.left.domain i)) (v : BondState (g.right.domain j)) :
    coupled g.law u v (fun _ _ => 1) ≤ 2 * separate g.law u v (fun _ _ => 1) ∧
    (¬ Arm.Bad g.core (g.left.wall i) u → ¬ Arm.Bad g.shell (g.right.wall j) v →
      ∀ F : Pair, Test g.core g.shell F → (∀ σ τ, 0 ≤ F σ τ) →
        |coupled g.law u v F - separate g.law u v F| ≤
          C * ((g.radius i:ℝ) / g.reverse j)^(2*γ) * separate g.law u v F) :=
  h g.x g.Λ g.r g.n (g.radius i) (g.reverse j) g.start (g.start_le i)
    (g.separated hm hs) (g.reverse_le j) g.inside u v

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
end
