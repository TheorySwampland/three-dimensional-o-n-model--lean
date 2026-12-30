module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Staggered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis

/-! Sums of the correlation over staggered sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone.Pinch

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Cone
open Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch

variable {β : ℝ}

open Critical NonGaussian Threshold Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open Finset

variable {ν : Grid.Law} {s n b : ℕ} {t : Fin 3}

private theorem right (hν : Row β ν)
    (i : Fin n) (f : Fin n → ℝ)
    (h : ∀ j, i < j → f j ≤ Threshold.axial ν ((j.val-i.val)*s)) :
    (∑ j, if i < j then f j else 0) ≤ rowSum ν s n := by
  rw [← sum_filter, rowSum]
  refine sum_le_sum_of_injOn (fun j => j.val-i.val-1) ?_ ?_ ?_
    (fun _ _ _ => hν.axial_nonneg _)
  · intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    dsimp only at hab
    exact Fin.ext (by omega)
  · exact image_subset_iff.mpr fun j _ => mem_range.mpr (by omega)
  · intro j hj
    have he := (mem_filter.mp hj).2
    rw [show j.val-i.val-1+1 = j.val-i.val by omega]
    exact h j he

private theorem left (hν : Row β ν)
    (i : Fin n) (f : Fin n → ℝ)
    (h : ∀ j, j < i → f j ≤ Threshold.axial ν ((i.val-j.val)*s)) :
    (∑ j, if j < i then f j else 0) ≤ rowSum ν s n := by
  rw [← sum_filter, rowSum]
  refine sum_le_sum_of_injOn (fun j => i.val-j.val-1) ?_ ?_ ?_
    (fun _ _ _ => hν.axial_nonneg _)
  · intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    dsimp only at hab
    exact Fin.ext (by omega)
  · exact image_subset_iff.mpr fun j _ => mem_range.mpr (by omega)
  · intro j hj
    have he := (mem_filter.mp hj).2
    rw [show i.val-j.val-1+1 = i.val-j.val by omega]
    exact h j he

/-- At most one insertion in either direction occurs at every multiple
of the minimal time gap. Its transverse coordinates are unrestricted. -/
theorem Spaced.row {x : Fin (n+b) → Site} (hx : Spaced (n := n) (b := b) t s x)
    (hν : Row β ν) (i : Fin n) :
    (∑ j : Fin n, if i = j then 0 else twoPoint ν (x (j.castAdd b) - x (i.castAdd b))) ≤
      2 * rowSum ν s n := by
  let f := fun j : Fin n => twoPoint ν (x (j.castAdd b) - x (i.castAdd b))
  have hr (j : Fin n) (hj : i < j) : f j ≤ Threshold.axial ν ((j.val-i.val)*s) := by
    refine (hν.twoPoint_le_axial _ t).trans (hν.axial_antitone ?_)
    rw [Pi.sub_apply]
    have hh := hx i j hj
    rw [← Nat.cast_mul] at hh
    omega
  have hl (j : Fin n) (hj : j < i) : f j ≤ Threshold.axial ν ((i.val-j.val)*s) := by
    refine (hν.twoPoint_le_axial _ t).trans (hν.axial_antitone ?_)
    rw [Pi.sub_apply]
    have hh := hx j i hj
    rw [← Nat.cast_mul] at hh
    omega
  rw [two_mul]
  refine le_trans (le_of_eq ?_) (add_le_add (right hν i f hr) (left hν i f hl))
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, not_lt.mpr h.le, f]
  · simp
  · simp [h, h.ne.symm, not_lt.mpr h.le, f]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone.Pinch
end
