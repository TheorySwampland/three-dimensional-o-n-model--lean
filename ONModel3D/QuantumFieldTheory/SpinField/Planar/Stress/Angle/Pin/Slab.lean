module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Pin.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Pin.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Pin.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Shift

/-! Pin the two sides of a slab inside the outer cube. The remaining first
coordinates run from r + 1 to 3r + 1. Translation by 2r + 1 identifies this
slab with the standard cylinder, with no change of the lateral boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open Current (standardCylinder standardCurvature)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

namespace Pin

variable {r : ℕ}

private def rightPart (r : ℕ) := above (box (4 * r)) (r + 1)

private def slab (r : ℕ) := below (rightPart r) (3 * r + 1)

private theorem lower_field (hr : 2 ≤ r) :
    boundary (box (4 * r)) (rightPart r) = sliceField (rightPart r) (r + 1) := by
  refine boundary_above fun x hx hx₀ => ?_
  rw [box_mem_iff] at hx ⊢
  intro i
  by_cases hi : i = 0
  · subst i
    rw [Pi.sub_apply, Pi.single_eq_same]
    omega
  · rw [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero]
    exact hx i

private theorem upper_field (hr : 2 ≤ r) :
    boundary (rightPart r) (slab r) = sliceField (slab r) (3 * r + 1) := by
  refine boundary_below fun x hx hx₀ => ?_
  rw [rightPart, mem_above, box_mem_iff] at hx ⊢
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i = 0
    · subst i
      rw [Pi.add_apply, Pi.single_eq_same]
      omega
    · rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
      exact hx.1 i
  · rw [Pi.add_apply, Pi.single_eq_same]
    omega

private theorem pin_twice (hr : 2 ≤ r) (t : ℝ) (ht : 0 < t) :
    latticeCross (box (4 * r)) (supported (box (4 * r)) (box r) t)
      (supported (box (4 * r)) (front (4 * r)) t) ≤
    latticeCross (slab r) (sliceField (slab r) (3 * r + 1)) (sliceField (slab r) (r + 1)) := by
  have h₁ : rightPart r ⊆ box (4 * r) := Finset.filter_subset _ _
  have h₂ : slab r ⊆ rightPart r := Finset.filter_subset _ _
  have hleft : latticeCross (box (4 * r)) (supported (box (4 * r)) (box r) t)
      (supported (box (4 * r)) (front (4 * r)) t) ≤
      latticeCross (rightPart r) (boundary (box (4 * r)) (rightPart r))
        (supported (rightPart r) (front (4 * r)) t) := by
    refine cross_le_pin h₁ (supported_nonneg _ _ ht.le) (supported_nonneg _ _ ht.le) ?_ ?_
    · intro x hx
      have hx₀ := (mem_above.mp hx).2
      refine ite_eq_right (fun h => ?_)
      have := (box_mem_iff _ _).mp h 0
      omega
    · intro x hx
      refine ite_eq_right (fun h => hx (mem_above.mpr ⟨x.property, ?_⟩))
      have := (mem_front.mp h).2
      omega
  rw [latticeCross_swap (rightPart r)] at hleft
  have hright : latticeCross (rightPart r) (supported (rightPart r) (front (4 * r)) t)
      (boundary (box (4 * r)) (rightPart r)) ≤
      latticeCross (slab r) (boundary (rightPart r) (slab r))
        (fun x => boundary (box (4 * r)) (rightPart r) ⟨x.val, h₂ x.property⟩) := by
    refine cross_le_pin h₂ (supported_nonneg _ _ ht.le) (boundary_nonneg _ _) ?_ ?_
    · intro x hx
      have hx₀ := (mem_below.mp hx).2
      refine ite_eq_right (fun h => ?_)
      have := (mem_front.mp h).2
      omega
    · intro x hx
      rw [lower_field hr]
      refine ite_eq_right (fun h => hx (mem_below.mpr ⟨x.property, ?_⟩))
      omega
  have hh := hleft.trans hright
  rw [upper_field hr, lower_field hr] at hh
  exact hh

private def center (r : ℕ) : Site := Pi.single 0 (2 * (r : ℤ) + 1)

private theorem mem_slab (hr : 2 ≤ r) (x : Site) :
    x ∈ slab r ↔ x - center r ∈ standardCylinder r := by
  rw [slab, mem_below, rightPart, mem_above, box_mem_iff,
    standardCylinder, Finset.mem_filter, box_mem_iff, abs_le, center, Pi.sub_apply,
    Pi.single_eq_same]
  constructor
  · rintro ⟨⟨hx, hl⟩, hu⟩
    refine ⟨fun i => ?_, by omega⟩
    by_cases hi : i = 0
    · subst i
      rw [Pi.sub_apply, Pi.single_eq_same]
      omega
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero]
      exact hx i
  · rintro ⟨hx, h⟩
    refine ⟨⟨fun i => ?_, by omega⟩, by omega⟩
    by_cases hi : i = 0
    · subst i
      omega
    · simpa only [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero] using hx i

private theorem slab_eq (hr : 2 ≤ r) :
    latticeCross (slab r) (sliceField (slab r) (3 * r + 1)) (sliceField (slab r) (r + 1)) =
      standardCurvature r := by
  let e := shiftEquiv (center r) (mem_slab hr)
  have he (z w : ℤ) (hw : w = z + (2 * (r : ℤ) + 1)) :
      sliceField (slab r) w = sliceField (standardCylinder r) z ∘ e := by
    funext x
    change (if x.val 0 = w then betaChi else 0) =
      if (x.val - center r) 0 = z then betaChi else 0
    simp only [center, Pi.sub_apply, Pi.single_eq_same, sub_eq_iff_eq_add, hw]
  rw [he r (3 * r + 1) (by omega), he (-(r : ℤ)) (r + 1) (by omega),
    latticeCross_equiv e (fun x y => shift_adjacent x.val y.val (center r))]
  exact latticeCross_standard r

end Pin

/-- The cross response between an inner cube and a single face of the outer
cube is controlled uniformly in the source strength by the standard twist. -/
theorem latticeCross_front {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : 0 < t) :
    latticeCross (box (4 * r)) (supported (box (4 * r)) (box r) t)
      (supported (box (4 * r)) (front (4 * r)) t) ≤ Current.standardCurvature r :=
  (Pin.pin_twice hr t ht).trans_eq (Pin.slab_eq hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
