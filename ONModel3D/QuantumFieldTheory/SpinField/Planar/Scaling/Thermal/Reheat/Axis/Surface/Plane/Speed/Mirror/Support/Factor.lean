module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Mirror
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Mirror
import Mathlib.Tactic.Ring

/-! Half-weights multiply across disjoint collars and reflect under
spatial mirrors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Support

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open StatisticalMechanics.PhaseDiagram.Pressure
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row area area_plane hit flip_eq)
open Surface.Bridge (sideFactor)

variable (β : Band)

open Recovery.Plane.Sheet.Mirror (Gate reflection)
open Recovery.Plane.Sheet.Mirror.Support (flat_union incident_disjoint turn_union_left
  reflectGate mirror_step mirror_twice energy_mirror area_flip reflection_turn
  reflection_commute hit_reflected reflected)

variable {D E : Finset Site} {g gD gE : Site → Rot 2}

private theorem flatWeight_union (h : Disjoint (incidentBonds D) (incidentBonds E))
    (hgD : ∀ x ∈ D, g x = gD x) (hgE : ∀ x ∈ E, g x = gE x) (σ : Config) :
    flatWeight (β : ℝ) 0 (D ∪ E) g σ =
      flatWeight (β : ℝ) 0 D gD σ * flatWeight (β : ℝ) 0 E gE σ := by
  have hf : Disjoint (flatBonds 0 D) (flatBonds 0 E) :=
    h.mono (fun _ he => (Finset.mem_filter.mp he).1) (fun _ he => (Finset.mem_filter.mp he).1)
  simp only [flatWeight_apply,← Real.exp_add,← mul_add,energy_apply,← Finset.sum_sub_distrib]
  rw [flat_union,Finset.sum_union hf]
  apply congrArg (fun x : ℝ => Real.exp ((β : ℝ)*x))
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
    front (β : ℝ) 0 (D ∪ E) g σ = front (β : ℝ) 0 D gD σ * front (β : ℝ) 0 E gE σ := by
  rw [front_apply,front_apply,front_apply,Finset.prod_union h]
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun x hx => by rw [hgD x hx]
  · exact Finset.prod_congr rfl fun x hx => by rw [hgE x hx]

theorem side_factor_union_of_agree (s t : Finset Bit)
    (h : Disjoint (neighborhood (area s)) (area t))
    (hgD : ∀ x ∈ area s, g x = gD x) (hgE : ∀ x ∈ area t, g x = gE x) (σ : Config) :
    sideFactor β (s ∪ t) g σ = sideFactor β s gD σ * sideFactor β t gE σ := by
  have ha : area (s ∪ t) = area s ∪ area t := Finset.image_union s t
  have hd : Disjoint (area s) (area t) := h.mono_left (subset_neighborhood _)
  rw [sideFactor,sideFactor,sideFactor,ha,
    flatWeight_union β (incident_disjoint h) hgD hgE,
    Real.sqrt_mul (flatWeight_pos ..).le,front_union β hd hgD hgE]
  ring

theorem side_factor_union (s t : Finset Bit) (gD gE : Site → Rot 2)
    (h : Disjoint (neighborhood (area s)) (area t)) (σ : Config) :
    sideFactor β (s ∪ t) (fun x => if x ∈ area s then gD x else gE x) σ =
      sideFactor β s gD σ * sideFactor β t gE σ := by
  refine side_factor_union_of_agree β s t h (fun x hx => ite_eq_left hx) ?_ σ
  intro x hx
  exact ite_eq_right (fun hs => Finset.disjoint_left.mp h (subset_neighborhood _ hs) hx)

private theorem front_mirror {j : Fin 3} (hj : j ≠ 0) (m : ℤ)
    (D : Finset Site) (g : Site → Rot 2) (σ : Config) :
    front (β : ℝ) 0 (D.map (mirror j m).toEmbedding) (fun u => g (mirror j m u)) σ =
      front (β : ℝ) 0 D g (reflection j m σ) := by
  rw [front_apply,front_apply,Finset.prod_map]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [normalWeight_apply,normalWeight_apply]
  have he₀ : reflection j m σ u = σ (mirror j m u) := rfl
  have he₁ : reflection j m σ (u + Pi.single 0 1) = σ (mirror j m u + Pi.single 0 1) :=
    congrArg σ (mirror_step hj.symm m u)
  simp only [Equiv.toEmbedding_apply,mirror_twice,he₀,he₁]

theorem factor_reflectGate {j : Fin 3} (hj : j ≠ 0) (m : ℤ)
    {s : Finset Bit} {x y : Row s} (B : Gate x y) (σ : Config) :
    Block.factor β (reflectGate hj m B) σ = Block.factor β B (reflection j m σ) := by
  change sideFactor β (Recovery.Plane.Sheet.Mirror.Support.flip j m s) (fun u => B.rot (mirror j m u)) σ =
    sideFactor β s B.rot (reflection j m σ)
  rw [sideFactor,sideFactor,area_flip hj,flatWeight_apply,flatWeight_apply,
    energy_mirror,energy_mirror,reflection_turn,front_mirror β hj]
  have h (τ : Config) : CenterPlane.flip 0 τ = reflection 0 0 τ := (flip_eq τ).symm
  rw [h,h,reflection_commute hj]

theorem value_reflectGate {j : Fin 3} (hj : j ≠ 0) (m : ℤ)
    {s : Finset Bit} {x y : Row s} (B : Gate x y) (σ : Config) :
    Block.value β (reflectGate hj m B) σ = conj (Block.value β B (reflection j m σ)) := by
  unfold Block.value
  have he := hit_reflected hj m x σ
  by_cases hs : σ ∈ hit (reflected j m s x)
  · rw [Set.indicator_of_mem hs,Set.indicator_of_mem (he.mp hs),factor_reflectGate,
      reflection_commute hj,Complex.conj_ofReal]
  · rw [Set.indicator_of_notMem hs,Set.indicator_of_notMem (mt he.mpr hs),map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Support
end
