module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Far
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Grid.Partition

/-! Each auxiliary edge points into the cell. Both orientations have
the same axial two-point value, including at an outer face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)
open MeasureTheory NearLeg NearLeg.Mirror
open NearLeg.Label (Location Layout zone localSites far_ne)
open Dipole.Label (Far)
open Encounter

variable {x y u v o : Site} {r d l : ℕ}

def Offset (r : ℕ) (x y : Site) : Prop := y = tip r 0 x ∨ x = tip r 0 y

def shift (o : Site) (r : ℕ) (x : Site) : Site :=
  if o 0 + r ≤ x 0 then x - Pi.single 0 (r:ℤ) else tip r 0 x

theorem offset (o : Site) (r : ℕ) (x : Site) : Offset r x (shift o r x) := by
  rw [shift]
  split
  · exact .inr (sub_add_cancel _ _).symm
  · exact .inl rfl

theorem shift_mem (h : 2*r ≤ l) (hx : x ∈ cube o l) : shift o r x ∈ cube o l := by
  refine mem_cube.mpr fun i => ?_
  have hi := mem_cube.mp hx i
  by_cases he : i = 0
  · subst i
    unfold shift
    split <;> simp only [tip,Pi.sub_apply,Pi.add_apply,Pi.single_eq_same] <;> omega
  unfold shift
  split <;> simpa only [tip,Pi.sub_apply,Pi.add_apply,Pi.single_eq_of_ne he,sub_zero,add_zero]
    using hi

theorem Offset.dist (h : Offset r x y) : dist y x = r := by
  rcases h with rfl|rfl
  · exact tip_dist ..
  · rw [dist_comm,tip_dist]

theorem Offset.value (h : Offset r x y) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    twoPoint ν (x-y) = Threshold.axial ν r := by
  rcases h with rfl|rfl
  · rw [← neg_sub,Threshold.twoPoint_neg hν,tip_axial hν]
  · exact tip_axial hν ..

theorem cross (hu : dist u x ≤ r) (hv : dist v y ≤ r) (h : Far (d+2*r) x y) :
    Far d u v := by
  rw [dist_comm] at hu
  unfold Far at *
  push_cast at h
  linarith only [hu,hv,h,dist_triangle x u y,dist_triangle u v y]

theorem Offset.separate (h : Offset r x u) (hz : zone r x v) (hne : u ≠ v) : Far r u v := by
  rcases h with hu|hu
  · exact zone.separate (.inr ⟨0,hu⟩) hz hne
  subst x
  rcases hz with rfl|⟨i,rfl⟩
  · rw [Far,dist_comm,tip_dist]
  have ht := dist_le_pi_dist u (tip r i (tip r 0 u)) 0
  rw [Int.dist_eq] at ht
  refine le_trans ?_ ht
  by_cases h : (0:Fin 3) = i
  · subst i
    simp only [tip,Pi.add_apply,Pi.single_eq_same]
    push_cast
    linarith only [neg_le_abs ((u 0:ℝ) - (u 0 + r + r)),Nat.cast_nonneg (α := ℝ) r]
  simp only [tip,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne h,add_zero]
  push_cast
  linarith only [neg_le_abs ((u 0:ℝ) - (u 0 + r))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
end
