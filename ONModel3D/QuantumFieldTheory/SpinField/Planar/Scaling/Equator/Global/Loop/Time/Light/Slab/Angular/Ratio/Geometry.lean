module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Switch.Period
import Mathlib.Tactic.FinCases

/-! # The sites and directed bonds of a finite plane update -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy StatisticalMechanics
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area area_plane place_zero place_inj)
open PhaseDiagram PhaseDiagram.Pressure

variable {b d : ℕ+}

/-- Read the two coordinates of the plane in the translated periodic section. -/
def sectionAt (a : Flat.Section b d) (z : Sweep.Site) : Flat.Section b d :=
  ((z 0 : ZMod b.val), (z 1 : ZMod d.val)) + a

def edgeStep (j : Fin 2) : Sweep.Site := Pi.single j 1

def sectionStep (b d : ℕ+) (j : Fin 2) : Flat.Section b d :=
  if j = 0 then (1, 0) else (0, 1)

theorem sectionAt_step (a : Flat.Section b d) (z : Sweep.Site) (j : Fin 2) :
    sectionAt a (z + edgeStep j) = sectionAt a z + sectionStep b d j := by
  fin_cases j <;> apply Prod.ext <;>
    simp [sectionAt, edgeStep, sectionStep, Int.cast_add, add_comm, add_assoc]

theorem place_step (z : Sweep.Site) (j : Fin 2) :
    place (z + edgeStep j) = place z + Pi.single j.succ 1 := by
  funext k
  fin_cases j <;> fin_cases k <;> simp [place, edgeStep]

/-- Initial endpoints of positively oriented bonds incident to the given region. -/
def edgeStarts (A : Finset Sweep.Site) (j : Fin 2) : Finset Sweep.Site :=
  A ∪ A.image (· - edgeStep j)

theorem mem_edgeStarts {A : Finset Sweep.Site} {j : Fin 2} {z : Sweep.Site} :
    z ∈ edgeStarts A j ↔ z ∈ A ∨ z + edgeStep j ∈ A := by
  rw [edgeStarts, Finset.mem_union, Finset.mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [sub_add_cancel]
  · intro h
    exact ⟨z + edgeStep j, h, add_sub_cancel_right _ _⟩

/-- The changed sites and every horizontal neighbor of a changed site. -/
def edgeNeighbourhood (A : Finset Sweep.Site) : Finset Sweep.Site :=
  Finset.univ.biUnion fun j : Fin 2 => edgeStarts A j ∪ (edgeStarts A j).image (· + edgeStep j)

theorem edgeStart_mem_neighbourhood {A : Finset Sweep.Site} {j : Fin 2} {z : Sweep.Site}
    (hz : z ∈ edgeStarts A j) : z ∈ edgeNeighbourhood A :=
  Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hz⟩

theorem edgeEnd_mem_neighbourhood {A : Finset Sweep.Site} {j : Fin 2} {z : Sweep.Site}
    (hz : z ∈ edgeStarts A j) : z + edgeStep j ∈ edgeNeighbourhood A :=
  Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _
    (Finset.mem_image_of_mem _ hz)⟩

theorem subset_edgeNeighbourhood (A : Finset Sweep.Site) : A ⊆ edgeNeighbourhood A :=
  fun _ hz => edgeStart_mem_neighbourhood (j := 0) (mem_edgeStarts.mpr (.inl hz))

theorem area_eq_image (s : Finset Bit) : area s = (s.image Prod.fst).image place := by
  rw [Finset.image_image]
  rfl

theorem place_mem_area {s : Finset Bit} {z : Sweep.Site} :
    place z ∈ area s ↔ z ∈ s.image Prod.fst := by
  rw [area_eq_image, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, he⟩
    exact place_inj he ▸ hx
  · intro h
    exact ⟨z, h, rfl⟩

private theorem place_of_plane {x : Site} (hx : x 0 = 0) : ∃ z : Sweep.Site, place z = x := by
  refine ⟨![x 1, x 2], ?_⟩
  funext k
  fin_cases k <;> simp [place, hx]

theorem mem_flatBonds {s : Finset Bit} {e : LatticeBond} :
    e ∈ CenterPlane.flatBonds 0 (area s) ↔
      ∃ (j : Fin 2) (z : Sweep.Site), z ∈ edgeStarts (s.image Prod.fst) j ∧ e = (place z, j.succ) := by
  rcases e with ⟨x, k⟩
  constructor
  · intro he
    obtain ⟨hi, hk⟩ := Finset.mem_filter.mp he
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    have hx : x 0 = 0 := by
      rcases mem_incident.mp hi with h | h
      · exact area_plane s h
      · have hz : target (x, j.succ) 0 = 0 := area_plane s h
        simpa [target, j.succ_ne_zero] using hz
    obtain ⟨z, rfl⟩ := place_of_plane hx
    refine ⟨j, z, mem_edgeStarts.mpr ?_, rfl⟩
    have h := mem_incident.mp hi
    change place z ∈ area s ∨ place z + Pi.single j.succ 1 ∈ area s at h
    rw [← place_step, place_mem_area, place_mem_area] at h
    exact h
  · rintro ⟨j, z, hz, he⟩
    have hx : x = place z := congrArg Prod.fst he
    have hk : k = j.succ := congrArg Prod.snd he
    subst x
    subst k
    refine Finset.mem_filter.mpr ⟨mem_incident.mpr ?_, j.succ_ne_zero⟩
    change place z ∈ area s ∨ place z + Pi.single j.succ 1 ∈ area s
    rw [← place_step, place_mem_area, place_mem_area]
    exact mem_edgeStarts.mp hz

/-- Sum over the horizontal incident bonds in the two positive orientations. -/
theorem sum_flatBonds {s : Finset Bit} (f : LatticeBond → ℝ) :
    (∑ e ∈ CenterPlane.flatBonds 0 (area s), f e) =
      ∑ j : Fin 2, ∑ z ∈ edgeStarts (s.image Prod.fst) j, f (place z, j.succ) := by
  rw [Finset.sum_sigma' Finset.univ (edgeStarts (s.image Prod.fst))
    (fun j z => f (place z, j.succ))]
  symm
  apply Finset.sum_bij (fun z _ => (place z.2, z.1.succ))
  · intro z hz
    exact mem_flatBonds.mpr ⟨z.1, z.2, (Finset.mem_sigma.mp hz).2, rfl⟩
  · rintro ⟨j, z⟩ _ ⟨k, w⟩ _ he
    have hj : j = k := Fin.succ_injective _ (congrArg Prod.snd he)
    have hz : z = w := place_inj (congrArg Prod.fst he)
    subst k
    subst w
    rfl
  · intro e he
    obtain ⟨j, z, hz, rfl⟩ := mem_flatBonds.mp he
    exact ⟨⟨j, z⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
  · intros
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
