module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Graph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The lower envelope of cones with variable base radii.
A nearest cone controls the lattice distance to its centre, and
the envelope changes by at most one across a bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar

open Finset StatisticalMechanics
open Equator.Plane (place)
open Equator.Prior (Adjacent)
open UniqueCFT.Entropy

variable {P : Finset Sweep.Site} {x y : Site}
    {i : Sweep.Site}

def path (x : Site) (i : Sweep.Site) : ℝ :=
  |(x 0:ℝ)| + (|(x 1:ℝ) - i 0| + |(x 2:ℝ) - i 1|)

theorem path_zero (i : Sweep.Site) : path (place i) i = 0 := by simp [path,place]

theorem path_ge (x : Site) (i : Sweep.Site) : dist x (place i) ≤ path x i := by
  unfold path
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

theorem path_diff (x y : Site) (i : Sweep.Site) : path y i ≤ path x i +
    (|(y 0:ℝ) - x 0| + |(y 1:ℝ) - x 1| + |(y 2:ℝ) - x 2|) := by
  unfold path
  linarith only [abs_sub_abs_le_abs_sub (y 0:ℝ) (x 0),abs_sub_le (y 1:ℝ) (x 1) (i 0),
    abs_sub_le (y 2:ℝ) (x 2) (i 1)]

theorem path_le (x y : Site) (i : Sweep.Site) : path y i ≤ path x i + 3*dist x y := by
  have hu (k : Fin 3) := (dist_pi_le_iff (dist_nonneg (x := y) (y := x))).mp le_rfl k
  simp only [Int.dist_eq,dist_comm y x] at hu
  linarith only [path_diff x y i,hu 0,hu 1,hu 2]

theorem path_step (h : Adjacent x y) (i : Sweep.Site) : path y i ≤ path x i + 1 := by
  have he (r : Fin 3) (u v : Site) (hv : v = u + Pi.single r 1) :
      |(v 0:ℝ) - u 0| + |(v 1:ℝ) - u 1| + |(v 2:ℝ) - u 2| = 1 := by
    subst v
    fin_cases r <;> simp
  refine (path_diff x y i).trans (add_le_add le_rfl (le_of_eq ?_))
  obtain ⟨r,hr|hr⟩ := h
  · exact he r x y hr
  rw [abs_sub_comm,abs_sub_comm (y 1:ℝ),abs_sub_comm (y 2:ℝ)]
  exact he r y x hr

def close (P : Finset Sweep.Site) (a : Site → ℝ) (j : ℝ) (x : Site) :=
  ∃ i ∈ P, path x i ≤ j * a (place i)

variable (hp : P.Nonempty) (a : Site → ℝ) (j : ℝ)

def cone (u v : ℝ) (i : Sweep.Site) : ℝ :=
  |u - (i 0:ℝ)| + |v - (i 1:ℝ)| - j * a (place i)

def floorAt (u v : ℝ) := (P.image (cone a j u v)).min' (hp.image _)

def height (x : Site) := |(x 0:ℝ)| + floorAt hp a j (x 1) (x 2)

private theorem lowest (u v : ℝ) : ∃ i ∈ P, floorAt hp a j u v = cone a j u v i := by
  obtain ⟨i,hi,he⟩ := mem_image.mp (min'_mem _ (hp.image (cone a j u v)))
  exact ⟨i,hi,he.symm⟩

private theorem floor_le (hi : i ∈ P) (u v : ℝ) : floorAt hp a j u v ≤ cone a j u v i :=
  min'_le _ _ (mem_image_of_mem (cone a j u v) hi)

theorem slope (u v s t : ℝ) :
    floorAt hp a j u v ≤ floorAt hp a j s t + |u-s| + |v-t| := by
  obtain ⟨i,hi,he⟩ := lowest hp a j s t
  have h := floor_le hp a j hi u v
  unfold cone at he h
  linarith only [he,h,abs_sub_le u s (i 0:ℝ),abs_sub_le v t (i 1:ℝ)]

theorem origin (x : Site) : ∃ i ∈ P, height hp a j x = path x i - j * a (place i) := by
  obtain ⟨i,hi,he⟩ := lowest hp a j (x 1) (x 2)
  exact ⟨i,hi,by rw [height,he,cone,path,← add_sub_assoc]⟩

theorem height_le (x : Site) (hi : i ∈ P) :
    height hp a j x ≤ path x i - j * a (place i) := by
  rw [height,path,add_sub_assoc]
  exact add_le_add le_rfl (floor_le hp a j hi _ _)

theorem height_step (h : Adjacent x y) : height hp a j y ≤ height hp a j x + 1 := by
  obtain ⟨i,hi,he⟩ := origin hp a j x
  linarith only [he,height_le hp a j y hi,path_step h i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar
end
