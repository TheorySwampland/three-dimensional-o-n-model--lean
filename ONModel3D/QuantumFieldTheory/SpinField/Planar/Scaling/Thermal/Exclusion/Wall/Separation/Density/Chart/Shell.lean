module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Tile
import Mathlib.Tactic.Linarith

/-! Every point off the seams has a unique choice of axis intervals. The width of the enlarged lattice patch gives a lower distance to its exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open Critical StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)


variable {n w : ℕ}

def band (n : ℕ) (x : ℤ) : Fin 3 :=
  if x < -3*(n:ℤ) then 0 else if 3*(n:ℤ) < x then 2 else 1

theorem choose_band (hw : 1 ≤ w) (hn : 32*w ≤ n) {x : ℤ}
    (hx : -(4*n:ℤ) ≤ x ∧ x ≤ (4*n:ℤ))
    (h : 4*(w:ℤ) < |(|x| - 3*(n:ℤ))|) :
    low (n:ℤ) w (band n x) ≤ x ∧ x ≤ high (n:ℤ) w (band n x) := by
  rw [lt_abs] at h
  by_cases hz : 0 ≤ x
  · rw [abs_of_nonneg hz] at h
    simp only [band,low,high]
    split_ifs <;> omega
  rw [abs_of_neg (lt_of_not_ge hz)] at h
  simp only [band,low,high]
  split_ifs <;> omega

theorem shell (hw : 1 ≤ w) (hn : 32*w ≤ n) (x : Site) (hx : x ∈ box (4*n))
    (hx' : ∃ k : Fin 3, |x k| = 4*(n:ℤ))
    (hg : ∀ k, 4*(w:ℤ) < |(|x k| - 3*(n:ℤ))|) :
    x ∈ ⋃ i, patch n w i := by
  obtain ⟨j,hj⟩ := hx'
  have hp : band n (x j) ≠ 1 := by
    by_cases hz : 0 ≤ x j
    · rw [abs_of_nonneg hz] at hj
      unfold band
      split_ifs <;> omega
    rw [abs_of_neg (lt_of_not_ge hz)] at hj
    unfold band
    split_ifs <;> omega

  refine Set.mem_iUnion.mpr ⟨⟨fun i => band n (x i),j,hp⟩,mem_patch.mpr fun i => ?_⟩
  refine choose_band hw hn ?_ (hg i)
  have ht := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hx i
  push_cast at ht
  exact ht

theorem gap {n w : ℤ} (i : Tile) {x y : Site}
    (hx : x ∈ patch n w i) (hy : y ∈ rim (surround n w i)) : (w:ℝ) ≤ ‖x-y‖ := by
  by_contra! hn
  have hy' := (Finset.mem_sdiff.mp hy).2
  apply hy'
  refine mem_surround.mpr fun j => ?_
  have k := (norm_le_pi_norm (x-y) j).trans hn.le
  rw [Pi.sub_apply,Int.norm_eq_abs,Int.cast_sub] at k
  have hc : |x j-y j| ≤ w := by exact_mod_cast k
  rw [abs_le] at hc
  have h := mem_patch.mp hx j
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
