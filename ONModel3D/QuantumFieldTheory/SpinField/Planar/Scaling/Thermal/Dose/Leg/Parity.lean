module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Flip

/-! Resolve an odd state for one half-turn into its two axial
components. This keeps the neutral endpoint fixed only under
the specified turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

theorem axial_flip (hx : x ∈ axial K Δ i) (hj : i ≠ j) : flip K Δ j x = -x :=
  hx.2 _ _ (pair_lt j) (pair_of_ne hj)

theorem full_indices (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  revert l hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem mem_axial (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hx : x ∈ realSpan K Δ)
    (hj : flip K Δ j x = -x) (hk : flip K Δ k x = -x) : x ∈ axial K Δ i := by
  refine ⟨hx,fun a b hab hi => ?_⟩
  obtain ⟨l,hl⟩ := pair_exists hab
  have hn : i ≠ l := by
    rintro rfl
    have hne := pair_ne i
    rw [hl] at hne
    exact hi.elim hne.1 hne.2
  have hf : flip K Δ l x = -x := by
    rcases full_indices hij hik hjk l with rfl | rfl | rfl
    · exact absurd rfl hn
    · exact hj
    · exact hk
  rwa [flip,hl] at hf

def mean (i : Fin 3) (x : Magnetic K Δ) := (1/2:ℝ) • (x + flip K Δ i x)

def deviation (i : Fin 3) (x : Magnetic K Δ) := (1/2:ℝ) • (x - flip K Δ i x)

theorem assemble (i : Fin 3) (x : Magnetic K Δ) : mean i x + deviation i x = x := by
  unfold mean deviation
  module

variable (h : Geometry K Δ)
include h

theorem Geometry.mean_mem (hx : x ∈ realSpan K Δ) (i : Fin 3) : mean i x ∈ realSpan K Δ :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ hx (h.flip_real hx i))

theorem Geometry.deviation_mem (hx : x ∈ realSpan K Δ) (i : Fin 3) :
    deviation i x ∈ realSpan K Δ :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ hx (h.flip_real hx i))

theorem Geometry.even (i : Fin 3) (x : Magnetic K Δ) : flip K Δ i (mean i x) = mean i x := by
  rw [mean,map_smul,map_add,h.flip_twice,add_comm]

theorem Geometry.odd (i : Fin 3) (x : Magnetic K Δ) :
    flip K Δ i (deviation i x) = -deviation i x := by
  rw [deviation,map_smul,map_sub,h.flip_twice,← neg_sub,smul_neg]

theorem Geometry.split (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : x ∈ realSpan K Δ) (hi : flip K Δ i x = -x) :
    deviation k x ∈ axial K Δ j ∧ mean k x ∈ axial K Δ k := by
  have hf : flip K Δ j x = -flip K Δ k x := by
    rw [← h.flip_comp hik.symm hjk.symm hij,hi,map_neg]
  constructor
  · refine mem_axial hij.symm hjk hik (h.deviation_mem hx k) ?_ (h.odd _ _)
    rw [deviation,map_smul,map_sub,hi,h.flip_comp hik hij hjk.symm,hf]
    module
  · refine mem_axial hik.symm hjk.symm hij (h.mean_mem hx k) ?_ ?_
    · rw [mean,map_smul,map_add,hi,h.flip_comp hik hij hjk.symm,hf]
      module
    · rw [mean,map_smul,map_add,h.flip_comp hjk hij.symm hik.symm,hf,hi]
      module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
