module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Region
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Integer rounding for open rectangles and the exterior of their
closures. A point exactly on the limiting face belongs to neither
open observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical Filter QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open scoped Topology

theorem distance (a : Spacing) (x y : Site) :
    dist (location a x) (location a y) = a.val * ‖x-y‖ := by
  have h : location a x - location a y = location a (x-y) := by
    funext i
    simp [location,mul_sub]
  rw [dist_eq_norm,h]
  exact norm_sample_site a (x-y)

def opened (a : Spacing) (u v : Point 2) : Site × Site :=
  (fun j => ⌊u j/a.val⌋ + 1,fun j => ⌈v j/a.val⌉ - 1)

def closed (a : Spacing) (u v : Point 2) : Site × Site :=
  (fun j => ⌈u j/a.val⌉,fun j => ⌊v j/a.val⌋)

theorem opened_eq (a : Spacing) (u v : Point 2) :
    location a ⁻¹' Placement.inside u v = (rect (opened a u v) : Set Site) := by
  ext x
  rw [Set.mem_preimage,Finset.mem_coe,mem_rect]
  refine forall_congr' fun j => ?_
  change (u j < a.val*x j ∧ a.val*x j < v j) ↔
    ⌊u j/a.val⌋ + 1 ≤ x j ∧ x j ≤ ⌈v j/a.val⌉ - 1
  rw [← div_lt_iff₀' a.property,← lt_div_iff₀' a.property,← Int.floor_lt,← Int.lt_ceil]
  omega

theorem closed_eq (a : Spacing) (u v : Point 2) :
    location a ⁻¹' Placement.outside u v = (rect (closed a u v) : Set Site)ᶜ := by
  ext x
  rw [Set.mem_preimage,Set.mem_compl_iff,Finset.mem_coe,mem_rect,not_forall]
  refine exists_congr fun j => ?_
  change (a.val*x j < u j ∨ v j < a.val*x j) ↔
    ¬ (⌈u j/a.val⌉ ≤ x j ∧ x j ≤ ⌊v j/a.val⌋)
  rw [Int.ceil_le,Int.le_floor,div_le_iff₀' a.property,le_div_iff₀' a.property]
  exact (not_and_or.trans (or_congr not_le not_le)).symm

private theorem corners (t : ℝ) (a : Spacing) :
    |a.val * ((⌊t/a.val⌋ + 1 : ℤ) : ℝ) - t| ≤ a.val ∧
    |a.val * ((⌈t/a.val⌉ - 1 : ℤ) : ℝ) - t| ≤ a.val ∧
    |a.val * (⌈t/a.val⌉ : ℝ) - t| ≤ a.val ∧
    |a.val * (⌊t/a.val⌋ : ℝ) - t| ≤ a.val := by
  have hl := (le_div_iff₀' a.property).mp (Int.floor_le (t/a.val))
  have hl' := (div_lt_iff₀' a.property).mp (Int.lt_floor_add_one (t/a.val))
  have hu := (div_le_iff₀' a.property).mp (Int.le_ceil (t/a.val))
  have hu' : (⌈t/a.val⌉ : ℝ) - 1 < t/a.val :=
    sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
  have hv := (lt_div_iff₀' a.property).mp hu'
  push_cast
  simp only [abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem control (a : Spacing) (u v : Point 2) (i : Fin 3) :
    |location a (opened a u v).1 i - u i| ≤ a.val ∧
    |location a (opened a u v).2 i - v i| ≤ a.val ∧
    |location a (closed a u v).1 i - u i| ≤ a.val ∧
    |location a (closed a u v).2 i - v i| ≤ a.val :=
  ⟨(corners (u i) a).1,(corners (v i) a).2.1,
    (corners (u i) a).2.2.1,(corners (v i) a).2.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
end
