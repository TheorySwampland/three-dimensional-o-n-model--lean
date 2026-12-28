module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Active

/-! Restrict volume to the actual transition shell. No observable is
needed outside the shell. We use a zero extension there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff
open QFTInfra.Foundation QFTInfra.CFT
open Stress.WardFlux (specialField special_smooth)
open MeasureTheory

variable {S : Finset (Point 2)} {x y : Point 2} {A D t ρ : ℝ}

abbrev Slots := List (Point 2 × Entry)

def area : Measure (Point 2) := volume.restrict (region (Point 2))

theorem area_le : area ≤ volume := Measure.restrict_le_self

theorem measurable_region : MeasurableSet (region (Point 2)) :=
  ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet

theorem area_finite : IsFiniteMeasure area := by
  refine isFiniteMeasure_restrict.mpr (ne_of_lt ?_)
  refine lt_of_le_of_lt (measure_mono ?_)
    (isCompact_closedBall (0:Point 2) 75).measure_lt_top
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hy.2.le

def Inside (s : Slots) : Prop := ∀ y ∈ Packing.sites s, y ∈ region (Point 2)

def Valid (s : Slots) := Packing.History fraction s ∧ Inside s

def extend (G : Slots → ℝ → ℝ) (s : Slots) (t : ℝ) : ℝ :=
  if Inside s then G s t else 0

theorem extend_eq {s : Slots} (h : Inside s) (G : Slots → ℝ → ℝ) : extend G s = G s := by
  funext t
  exact ite_eq_left h

theorem empty_inside : Inside [] := by simp [Inside,Packing.sites]

theorem inside_cons {s : Slots} (j : Entry) :
    Inside ((y,j)::s) ↔ y ∈ region (Point 2) ∧ Inside s := by
  simp [Inside,Packing.sites_cons]

theorem valid_cons {s : Slots} (j : Entry) :
    Valid ((y,j)::s) ↔ Valid s ∧ y ∈ region (Point 2) ∧ Admits fraction (Packing.sites s) y := by
  rw [Valid,inside_cons,Packing.History,Valid]
  tauto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
