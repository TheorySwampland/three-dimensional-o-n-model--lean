module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Belt.Side

/-! Retain the old weights on existing sites and use a common precision on the new strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Scaling.Equator.Window Stress.Fixed.Construction.Displacement.Report Finset

namespace Belt

variable {U V W : Finset Site} {L : Ramp.Panel} {s M : ℝ}

def table (s : ℝ) (V : Finset Site) : Ramp.Panel := ⟨V,fun _ => s⟩

def extend (L : Ramp.Panel) (s : ℝ) (V : Finset Site) : Ramp.Panel :=
  ⟨L.support ∪ V,fun i => if i ∈ L.support then L.weight i else s⟩

theorem table_part (s : ℝ) (h : U ⊆ V) : Part (table s U) (table s V) :=
  ⟨h,fun _ _ => rfl⟩

theorem extend_left (L : Ramp.Panel) (s : ℝ) (V : Finset Site) :
    Part L (extend L s V) :=
  ⟨subset_union_left,fun _ hi => (ite_eq_left hi).symm⟩

theorem extend_right (s : ℝ) (h : Disjoint L.support V) :
    Part (table s V) (extend L s V) := by
  refine ⟨subset_union_right,fun i hi => ?_⟩
  exact (ite_eq_right (show i ∉ L.support from fun hx => Finset.disjoint_left.mp h hx hi)).symm

theorem extend_fits (h : L.Fits U M) (hs : s ∈ Set.Icc 0 M) (hv : V ⊆ W) (hu : U ⊆ W) :
    (extend L s V).Fits W M := by
  refine ⟨union_subset (h.1.trans hu) hv,fun i _ => ?_⟩
  change (if i ∈ L.support then L.weight i else s) ∈ Set.Icc 0 M
  split
  · exact h.2 _ ‹_›
  exact hs

theorem extend_pair (h : L.Fits U M) (hs : s ∈ Set.Icc 0 M) (V : Finset Site) :
    (extend L s V).Fits (U ∪ V) M :=
  extend_fits h hs subset_union_right subset_union_left

end Belt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
