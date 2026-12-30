module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Distance in lattice steps to an arbitrary set of zero-time sites.
Its level sets are the union of two Lipschitz graphs, even when the
set has many connected components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Cut

open Finset StatisticalMechanics
open Equator.Plane (place)
open Equator.Prior (Adjacent)
open UniqueCFT.Entropy

variable {A : Finset Sweep.Site} (hA : A.Nonempty)

def length (u v : ℝ) (i : Sweep.Site) := |u - (i 0:ℝ)| + |v - (i 1:ℝ)|

def horizontal (u v : ℝ) := (A.image (length u v)).min' (hA.image _)

private theorem closest (u v : ℝ) :
    ∃ i ∈ A, horizontal hA u v = |u - (i 0:ℝ)| + |v - (i 1:ℝ)| := by
  obtain ⟨i,hi,he⟩ := mem_image.mp (min'_mem _ (hA.image (length u v)))
  exact ⟨i,hi,he.symm⟩

private theorem upper {i : Sweep.Site} (hi : i ∈ A) (u v : ℝ) :
    horizontal hA u v ≤ |u - (i 0:ℝ)| + |v - (i 1:ℝ)| :=
  min'_le _ _ (mem_image_of_mem (length u v) hi)

theorem slope (u v u' v' : ℝ) : horizontal hA u v ≤
    horizontal hA u' v' + |u-u'| + |v-v'| := by
  obtain ⟨i,hi,he⟩ := closest hA u' v'
  linarith only [he,upper hA hi u v,abs_sub_le u u' (i 0:ℝ),abs_sub_le v v' (i 1:ℝ)]

def height (x : Site) : ℝ := |(x 0:ℝ)| + horizontal hA (x 1) (x 2)

theorem nearest (x : Site) : ∃ i ∈ A, dist x (place i) ≤ height hA x := by
  obtain ⟨i,hi,he⟩ := closest hA (x 1) (x 2)
  refine ⟨i,hi,?_⟩
  rw [height,he]
  refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
  rw [Int.dist_eq]
  fin_cases j
  · change |(x 0:ℝ) - (0:ℤ)| ≤ _
    rw [Int.cast_zero,sub_zero]
    exact le_add_of_nonneg_right (by positivity)
  · change |(x 1:ℝ) - i 0| ≤ _
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_left (abs_nonneg _))
  · change |(x 2:ℝ) - i 1| ≤ _
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem height_le (x : Site) {i : Sweep.Site} (hi : i ∈ A) :
    height hA x ≤ 3 * dist x (place i) := by
  have hu (j : Fin 3) := (dist_pi_le_iff (dist_nonneg (x := x) (y := place i))).mp le_rfl j
  simp only [Int.dist_eq] at hu
  have h₀ : |(x 0:ℝ) - (0:ℤ)| ≤ dist x (place i) := hu 0
  rw [Int.cast_zero,sub_zero] at h₀
  have h₁ : |(x 1:ℝ) - i 0| ≤ dist x (place i) := hu 1
  have h₂ : |(x 2:ℝ) - i 1| ≤ dist x (place i) := hu 2
  rw [height]
  linarith only [h₀,h₁,h₂,upper hA hi (x 1) (x 2)]

theorem height_step {x y : Site} (h : Adjacent x y) : height hA y ≤ height hA x + 1 := by
  have he (i : Fin 3) (a b : Site) (hb : b = a + Pi.single i 1) :
      |(b 0:ℝ) - a 0| + |(b 1:ℝ) - a 1| + |(b 2:ℝ) - a 2| = 1 := by
    subst b
    fin_cases i <;> simp
  have ht : |(y 0:ℝ) - x 0| + |(y 1:ℝ) - x 1| + |(y 2:ℝ) - x 2| = 1 := by
    obtain ⟨i,hi | hi⟩ := h
    · exact he i x y hi
    rw [abs_sub_comm,abs_sub_comm (y 1:ℝ),abs_sub_comm (y 2:ℝ)]
    exact he i y x hi
  rw [height,height]
  linarith only [ht,slope hA (y 1) (y 2) (x 1) (x 2),
    abs_sub_abs_le_abs_sub (y 0:ℝ) (x 0)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Cut
end
