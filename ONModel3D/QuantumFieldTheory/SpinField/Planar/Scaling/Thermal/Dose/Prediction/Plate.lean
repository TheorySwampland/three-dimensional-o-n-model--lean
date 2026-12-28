module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Project

/-! Radius selection for the nonempty residual groups. Each radius
covers both a multiple of the group diameter and a fixed fraction of
all the neighbor radii in that group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Cumulant Forest Finset
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [DecidableEq I] {x : I → LatticeBond} {r : I → ℝ}
  {B η : ℝ} {A A' s : Finset I} {i j : I} {g : I → I} {K : ℕ}

def scales (B η : ℝ) (x : I → LatticeBond) (r : I → ℝ) (A : Finset I) : Finset ℝ :=
  insert 0 ((A.image fun i => η * r i) ∪
    ((A ×ˢ A).image fun p => B * distance x p.1 p.2))

def size (B η : ℝ) (x : I → LatticeBond) (r : I → ℝ) (A : Finset I) : ℝ :=
  (scales B η x r A).max' (insert_nonempty ..)

def radius (B η : ℝ) (x : I → LatticeBond) (r : I → ℝ) (A : Finset I) : ℕ :=
  ⌊size B η x r A / 32⌋₊

theorem size_nonneg (B η : ℝ) (x : I → LatticeBond) (r : I → ℝ) (A : Finset I) :
    0 ≤ size B η x r A := le_max' _ _ (mem_insert_self ..)

theorem near_le_size (hi : i ∈ A) : η * r i ≤ size B η x r A :=
  le_max' (scales B η x r A) _ (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩)))

theorem dist_le_size (hi : i ∈ A) (hj : j ∈ A) : B * distance x i j ≤ size B η x r A :=
  le_max' (scales B η x r A) _ (mem_insert_of_mem (mem_union_right _
    (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩)))

theorem radius_le (B η : ℝ) (x : I → LatticeBond) (r : I → ℝ) (A : Finset I) :
    32 * (radius B η x r A : ℝ) ≤ size B η x r A :=
  (le_div_iff₀' (by norm_num : (0:ℝ) < 32)).mp
    (Nat.floor_le (div_nonneg (size_nonneg ..) (by norm_num)))

theorem size_lt (B η : ℝ) (x : I → LatticeBond) (r : I → ℝ) (A : Finset I) :
    size B η x r A < 32 * ((radius B η x r A : ℝ)+1) :=
  (div_lt_iff₀' (by norm_num : (0:ℝ) < 32)).mp (Nat.lt_floor_add_one _)

variable [Fintype I]

theorem size_gap (hB : 1 ≤ B) (hs : Separated K B η x r g)
    (hA : A ∈ leftover g s) (hi : i ∈ A) (hne : g i ≠ g j) :
    size B η x r A ≤ 2 * gap (x i) (x j) := by
  have h := within_leftover hA
  have hD (u) (hu : u ∈ A) (v) (hv : v ∈ A) :
      B * distance x u v ≤ gap (x i) (x j) :=
    le_of_not_ge fun he => hs.2 i j hne (.inr ⟨u,mem_fiber.mpr (h u hu i hi),
      v,mem_fiber.mpr (h v hv i hi),he⟩)
  have hp := gap_pos (x i) (x j)
  refine max'_le (scales B η x r A) _ _ fun d hd => ?_
  rcases mem_insert.mp hd with rfl | hd
  · positivity
  rcases mem_union.mp hd with hd | hd
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    have hn : g u ≠ g j := (h u hu i hi).symm ▸ hne
    have h₁ : η * r u ≤ gap (x u) (x j) := le_of_not_ge fun he => hs.2 u j hn (.inl he)
    by_cases he : u = i
    · subst u
      linarith
    have h₂ := hD u hu i hi
    rw [distance,ite_eq_right he] at h₂
    have h₃ := gap_triangle (x u) (x j) (x i)
    rw [gap_comm (x j) (x i)] at h₃
    linarith only [h₁,h₂,h₃,le_mul_of_one_le_left (gap_pos (x u) (x i)).le hB]
  · obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hd
    exact (hD u (mem_product.mp hu).1 v (mem_product.mp hu).2).trans (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
