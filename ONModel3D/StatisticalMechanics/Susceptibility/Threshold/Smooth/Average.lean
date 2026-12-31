module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Order
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-! A finite averaging operator for each axis in a list of differences.
A unit difference followed by a length-`h` average in that axis equals
a difference of displacement `h` divided by `h`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth

open QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement (step step_mem add_mem origin_mem)
open QuantumFieldTheory.SpinField.Critical (Cut.box_subset)
open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

abbrev Table (E : Type*) := Site → E

def delta (i : Fin 3) (F : Table E) (x : Site) : E := F (x + step i) - F x

def mixed : List (Fin 3) → Table E → Table E
  | [], F => F
  | i :: I, F => delta i (mixed I F)

def mean (h : ℕ) (i : Fin 3) (F : Table E) (x : Site) : E :=
  (h : ℝ)⁻¹ • ∑ j ∈ range h, F (x + j • step i)

def average (h : ℕ) : List (Fin 3) → Table E → Table E
  | [], F => F
  | i :: I, F => mean h i (average h I F)

def remainder (h : ℕ) (I : List (Fin 3)) : ℕ → Table E → Table E
  | 0, F => F
  | m+1, F => remainder h I m F - average h I (remainder h I m F)

def smooth (h : ℕ) (I : List (Fin 3)) (m : ℕ) (F : Table E) : Table E :=
  F - remainder h I m F

variable (h : ℕ) (i j : Fin 3) (I : List (Fin 3)) (m : ℕ) (F G : Table E)

omit [Module ℝ E] in
theorem delta_sub : delta i (F - G) = delta i F - delta i G := by
  funext x
  simp only [delta, Pi.sub_apply]
  abel

theorem mean_sub : mean h i (F - G) = mean h i F - mean h i G := by
  funext x
  simp only [mean, Pi.sub_apply, sum_sub_distrib, smul_sub]

theorem mean_delta : mean h i (delta j F) = delta j (mean h i F) := by
  funext x
  simp only [mean, delta, sum_sub_distrib, smul_sub, add_right_comm x _ (step j)]

theorem average_sub : average h I (F - G) = average h I F - average h I G := by
  induction I with
  | nil => rfl
  | cons i I ih => rw [average, ih, mean_sub, average, average]

theorem average_delta : average h I (delta i F) = delta i (average h I F) := by
  induction I with
  | nil => rfl
  | cons j I ih => rw [average, ih, mean_delta, average]

theorem remainder_delta : remainder h I m (delta i F) = delta i (remainder h I m F) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [remainder, ih, average_delta, ← delta_sub, remainder]

theorem smooth_succ :
    smooth h I (m+1) F = average h I F + (smooth h I m F - average h I (smooth h I m F)) := by
  unfold smooth
  rw [remainder, average_sub]
  abel

omit [Module ℝ E] in
theorem sum_delta (x : Site) :
    ∑ a ∈ range h, delta i F (x + a • step i) = F (x + h • step i) - F x := by
  simpa only [delta, succ_nsmul, zero_smul, add_zero, add_assoc] using
    (sum_range_sub (fun j => F (x + j • step i)) h)

theorem mean_axis (x : Site) :
    mean h i (delta i F) x = (h : ℝ)⁻¹ • (F (x + h • step i) - F x) := by
  rw [mean, sum_delta]

theorem mean_unit : mean 1 i F = F := by
  funext x
  simp [mean]

theorem average_unit : average 1 I F = F := by
  induction I with
  | nil => rfl
  | cons j I ih => rw [average, ih, mean_unit]

theorem smooth_unit {m : ℕ} (hm : 0 < m) : smooth 1 I m F = F := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [smooth, remainder, average_unit, sub_self, sub_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth
end
