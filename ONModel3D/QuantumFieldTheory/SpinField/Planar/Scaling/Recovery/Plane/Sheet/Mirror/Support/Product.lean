module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support
import Mathlib.Tactic.Ring

/-! For two supports with no common incident bond, the actual
direction factor is the product of the two individual factors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure
open CenterPlane
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Config area sideFactor)
open NonGaussian (betaChi)

variable {D E : Finset Site} {g gD gE : Site → Rot 2}

private theorem incident_union (D E : Finset Site) :
    incidentBonds (D ∪ E) = incidentBonds D ∪ incidentBonds E := by
  ext e
  simp only [Finset.mem_union,mem_incident]
  tauto

private theorem incident_disjoint (h : Disjoint (neighborhood D) E) :
    Disjoint (incidentBonds D) (incidentBonds E) := by
  refine Finset.disjoint_left.mpr fun e hd he => ?_
  have hn := endpoints_mem hd
  rcases mem_incident.mp he with he|he
  · exact Finset.disjoint_left.mp h hn.1 he
  · exact Finset.disjoint_left.mp h hn.2 he

private theorem turn_union_left (h : Disjoint (incidentBonds D) (incidentBonds E))
    (hg : ∀ x ∈ D, g x = gD x) (σ : Config)
    {e : LatticeBond} (he : e ∈ incidentBonds D) {x : Site}
    (hx : x = e.1 ∨ x = target e) :
    turn (D ∪ E) g σ x = turn D gD σ x := by
  have hE : x ∉ E := by
    intro hm
    apply Finset.disjoint_left.mp h he
    apply mem_incident.mpr
    rcases hx with rfl|rfl
    · exact Or.inl hm
    · exact Or.inr hm
  by_cases hD : x ∈ D
  · simp [turn, hD, hg x hD]
  · simp [turn, hD, hE]

private theorem flat_union (D E : Finset Site) :
    flatBonds 0 (D ∪ E) = flatBonds 0 D ∪ flatBonds 0 E := by
  unfold flatBonds
  rw [incident_union,Finset.filter_union]

private theorem flatWeight_union (h : Disjoint (incidentBonds D) (incidentBonds E))
    (hgD : ∀ x ∈ D, g x = gD x) (hgE : ∀ x ∈ E, g x = gE x) (σ : Config) :
    flatWeight betaChi 0 (D ∪ E) g σ =
      flatWeight betaChi 0 D gD σ * flatWeight betaChi 0 E gE σ := by
  have hf : Disjoint (flatBonds 0 D) (flatBonds 0 E) :=
    h.mono (fun _ he => (Finset.mem_filter.mp he).1) (fun _ he => (Finset.mem_filter.mp he).1)
  simp only [flatWeight_apply,← Real.exp_add,← mul_add,energy_apply,← Finset.sum_sub_distrib]
  rw [flat_union,Finset.sum_union hf]
  apply congrArg (fun x : ℝ => Real.exp (betaChi*x))
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e he
    have hi := (Finset.mem_filter.mp he).1
    simp only [bondValue_apply,turn_union_left h hgD σ hi (Or.inl rfl),
      turn_union_left h hgD σ hi (Or.inr rfl)]
  · apply Finset.sum_congr rfl
    intro e he
    have hi := (Finset.mem_filter.mp he).1
    have hleft := turn_union_left h.symm hgE σ hi (x := e.1) (Or.inl rfl)
    have hright := turn_union_left h.symm hgE σ hi (x := target e) (Or.inr rfl)
    rw [Finset.union_comm E D] at hleft hright
    simp only [bondValue_apply,hleft,hright]

private theorem front_union (h : Disjoint D E)
    (hgD : ∀ x ∈ D, g x = gD x) (hgE : ∀ x ∈ E, g x = gE x) (σ : Config) :
    front betaChi 0 (D ∪ E) g σ = front betaChi 0 D gD σ * front betaChi 0 E gE σ := by
  rw [front_apply,front_apply,front_apply,Finset.prod_union h]
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun x hx => by rw [hgD x hx]
  · exact Finset.prod_congr rfl fun x hx => by rw [hgE x hx]

theorem side_factor_union_of_agree (s t : Finset Bit)
    (h : Disjoint (neighborhood (area s)) (area t))
    (hgD : ∀ x ∈ area s, g x = gD x) (hgE : ∀ x ∈ area t, g x = gE x) (σ : Config) :
    sideFactor (s ∪ t) g σ = sideFactor s gD σ * sideFactor t gE σ := by
  have ha : area (s ∪ t) = area s ∪ area t := Finset.image_union s t
  have hd : Disjoint (area s) (area t) := h.mono_left (subset_neighborhood _)
  rw [sideFactor,sideFactor,sideFactor,ha,
    flatWeight_union (incident_disjoint h) hgD hgE,
    Real.sqrt_mul (flatWeight_pos ..).le,front_union hd hgD hgE]
  ring

theorem side_factor_union (s t : Finset Bit) (gD gE : Site → Rot 2)
    (h : Disjoint (neighborhood (area s)) (area t)) (σ : Config) :
    sideFactor (s ∪ t) (fun x => if x ∈ area s then gD x else gE x) σ =
      sideFactor s gD σ * sideFactor t gE σ := by
  refine side_factor_union_of_agree s t h (fun x hx => ite_eq_left hx) ?_ σ
  intro x hx
  exact ite_eq_right (fun hs => Finset.disjoint_left.mp h (subset_neighborhood _ hs) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support
end
