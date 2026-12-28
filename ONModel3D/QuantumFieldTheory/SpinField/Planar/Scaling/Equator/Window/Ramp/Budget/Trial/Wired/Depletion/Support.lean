module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Definition
import Mathlib.Tactic.Linarith

/-! Trim each face patch to the actual exterior. The union still
contains the first exterior layer. The trimmed sets stay nontrivial
when the center lies at least one step beyond that layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open Thermal.Ring.Face (Index center center_mem)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Critical

variable {s d N t : ℕ}

def piece (N d t : ℕ) (j : Index 40) :=
  patch N t (center 40 t j) ∩ outside d N

def band (N d t : ℕ) := univ.biUnion (piece N d t)

theorem subset (j : Index 40) : piece N d t j ⊆ outside d N := inter_subset_right

theorem band_sub : band N d t ⊆ outside d N :=
  biUnion_subset.mpr fun j _ => subset j

theorem covered (ht : 1 ≤ t) (hd : 39*t ≤ d) (hu : d ≤ 40*t)
    (x : ↥(box N)) (hx : x ∈ outside d N) (hy : x.val ∈ box d) : x ∈ band N d t := by
  have he : d-1+1 = d := by omega
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp (skin_cover (d := d-1) ht
    (by rwa [he]) (by rwa [he]) x (by rwa [he]) (outside_iff.mp hx))
  exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hj',hx⟩⟩

theorem many (ht : 1 ≤ t) (hd : 1 ≤ d) (hu : d < 40*t) (hN : 41*t ≤ N) (j : Index 40) :
    (piece N d t j).Nontrivial := by
  have hp := patch_many (t := 1) le_rfl (by omega : 40*t+1 ≤ N) (center_mem 40 t j)
  apply hp.mono
  intro x hx
  have he := mem_patch.mp hx
  refine mem_inter.mpr ⟨mem_patch.mpr (Cut.box_subset ht he),outside_iff.mpr (fun hv => ?_)⟩
  have h₁ := mem_box_norm.mp he
  rw [norm_sub_rev,Nat.cast_one] at h₁
  have h₂ := mem_box_norm.mp hv
  rw [Nat.cast_sub hd,Nat.cast_one] at h₂
  linarith only [h₁,h₂,center_lower t j,norm_le_norm_sub_add (center 40 t j) x.val,
    show (d:ℝ) < 40*t by exact_mod_cast hu]

theorem far (hs : 1 ≤ s) (hd : 40*s ≤ d) (hu : d < 40*t) (hN : 41*t ≤ N)
    (j : Index 40) : Far s d (piece N d t j) (center 40 t j) := by
  have h := patch_far hs hd hu.le hN j
  refine ⟨hs,hd,h.room,many (by omega) (by omega) hu hN j,h.remote,
    fun x hx => h.away x (mem_inter.mp hx).1,?_⟩
  intro z hz u hu'
  obtain ⟨r,hr,hb,he⟩ := h.located z hz u hu'
  exact ⟨r,hr,fun x hx => hb x (mem_inter.mp hx).1,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
end
