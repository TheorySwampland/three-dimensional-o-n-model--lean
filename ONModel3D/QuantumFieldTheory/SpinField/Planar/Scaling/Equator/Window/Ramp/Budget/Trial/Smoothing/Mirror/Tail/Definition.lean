module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Definition

/-! # One source representative for each active magnetic component -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open XY.Current (internalBonds)
open Classical

variable {A U B Λ : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

open Stress.Fixed.Gap.Arm.Tail (Stage)

def rep (U : Finset Site) {A : Finset Site} (ω : BondState A) (i : Fin 2) (x : Site) : Site :=
  Stage.pick (fun y => y ∈ U ∧ connected ω i x y)

def active (U B : Finset Site) {A : Finset Site} (ω : BondState A) (i : Fin 2) :
    Finset Site :=
  (U.filter fun x => ∃ y ∈ B, connected ω i x y).image (rep U ω i)

def count (U B : Finset Site) {A : Finset Site} (ω : BondState A) : ℕ :=
  ∑ i, (active U B ω i).card

theorem rep_mem (hx : x ∈ U) :
    rep U ω i x ∈ U ∧ connected ω i x (rep U ω i x) := by
  have h : ∃ y, y ∈ U ∧ connected ω i x y := ⟨x,hx,Band.refl _ _ _⟩
  rw [rep,Stage.pick,dite_eq_left h]
  exact h.choose_spec

theorem rep_eq (h : connected ω i x y) : rep U ω i x = rep U ω i y :=
  congrArg Stage.pick (funext fun _ => propext <| and_congr_right fun _ =>
    ⟨fun hv => Band.trans (Band.symm h) hv,Band.trans h⟩)

theorem active_mem (hx : x ∈ U) (hz : ∃ z ∈ B, connected ω i x z) :
    rep U ω i x ∈ active U B ω i :=
  Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hz⟩,rfl⟩

theorem active_reaches (hx : x ∈ active U B ω i) :
    x ∈ U ∧ ∃ z ∈ B, connected ω i x z := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨h,z,hz,he⟩ := Finset.mem_filter.mp ha
  exact ⟨(rep_mem h).1,z,hz,Band.trans (Band.symm (rep_mem h).2) he⟩

theorem active_distinct (hx : x ∈ active U B ω i) (hy : y ∈ active U B ω i)
    (h : connected ω i x y) : x = y := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact rep_eq (Band.trans (rep_mem (Finset.mem_filter.mp ha).1).2
    (Band.trans h (Band.symm (rep_mem (Finset.mem_filter.mp hb).1).2)))

theorem active_fix (hx : x ∈ active U B ω i) : rep U ω i x = x := by
  obtain ⟨h,he⟩ := active_reaches hx
  exact active_distinct (active_mem h he) hx (Band.symm (rep_mem h).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail
end
