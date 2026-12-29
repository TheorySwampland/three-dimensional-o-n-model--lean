module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Avoidance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Threshold
import Mathlib.Tactic.Ring

/-! # Fixed-temperature crossings for the full endpoint sets

The public law depends only on the annulus and the pre-existing
record. The exceptional word set may depend on the endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power

open Finset StatisticalMechanics MeasureTheory
open NonGaussian (twoPoint)
open NonGaussian.Bridge (freeGraph ordinary)
open NonGaussian.Bridge.Prediction (observedSites misses)
open scoped ENNReal
open Equator.Window Equator.Window.Ramp Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan.Scale

variable {β : ℝ} {R K : ℕ} {c : Site} {D J Λ : Finset Site} {ν : State} {N η : ℝ}

/-- A short-occupation event for every pair of actual endpoints in
the finite graph, at its own inverse temperature. -/
def Crosses (ν : State) (hβ : 0 ≤ β) (g : Gap c R D)
    (J V Λ : Finset Site) (r : ℕ) (L δ : ℝ) : Prop :=
  ∀ x y : ↥Λ, x.val ∈ g.P → y.val ∈ g.Q →
    ∃ S : Set (List ↥Λ),
      (∑' a, S.indicator (ordinary (freeGraph hβ Λ) 1 x y) a) ≤
        ENNReal.ofReal δ * ENNReal.ofReal (twoPoint ν (y.val-x.val)) ∧
      ∀ a ∉ S, (∀ i ∈ a, i.val ∉ J) → L ≤ (Geometry.visited r V a).card

namespace Grid

variable (t : Grid ν R N) (g : Gap c R D)

theorem avoid (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (he : Real.exp (-(N^(epsilon t.α-2*η) / (2:ℝ)^31)) ≤ 1/N^K)
    (hc : Crosses ν hβ g J (t.V (t.U g J)) Λ t.r
      (Bridge.Mesh.threshold ν t.r N η) (1/N^K)) :
    ∀ x y : ↥Λ, x.val ∈ g.P → y.val ∈ g.Q →
      (∫ ω, (misses (freeGraph hβ Λ) (observedSites Λ (J ∪ t.A (t.U g J) ω)) x y).toReal
        ∂(t.law (t.U g J)).toMeasure) ≤ 2/N^K * twoPoint ν (y.val-x.val) := by
  have hn := t.size.base
  have hχ : 0 ≤ 1/N^K := by positivity
  have hl : N^(3-t.δ+(epsilon t.α-2*η))/2 ≤ Bridge.Mesh.threshold ν t.r N η := by
    rw [Grid.δ,Plan.Scale.d,Bridge.Mesh.threshold,
      show ∀ u v w : ℝ, 3-(u+v)+(v-2*w) = 3-u-2*w by intro u v w; ring]
    exact le_of_eq (by ring)
  have hz := (Real.exp_le_exp.mpr (neg_le_neg (t.size.exponent hl))).trans he
  intro x y hx hy
  obtain ⟨S,hs,hw⟩ := hc x y hx hy
  rw [show (2:ℝ)/N^K = 1/N^K + 1/N^K by rw [← add_div, one_add_one_eq_two]]
  refine Power.split hβ hν (t.law (t.U g J)) (A := fun ω => J ∪ t.A (t.U g J) ω)
    (fun _ => (Set.to_countable _).measurableSet) x y S hχ hχ hs ?_
  intro w _ hS
  exact (Geometry.clear_le t.size.positive t.size.side_pos Geometry.allowed_subset w
    (hw w hS)).trans (ENNReal.ofReal_le_ofReal hz)

theorem avoid_empty (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (he : Real.exp (-(N^(epsilon t.α-2*η) / (2:ℝ)^31)) ≤ 1/N^K)
    (hc : Crosses ν hβ g ∅ (t.V (t.U g ∅)) Λ t.r
      (Bridge.Mesh.threshold ν t.r N η) (1/N^K)) :
    ∀ x y : ↥Λ, x.val ∈ g.P → y.val ∈ g.Q →
      (∫ ω, (misses (freeGraph hβ Λ) (observedSites Λ (t.A (t.U g ∅) ω)) x y).toReal
        ∂(t.law (t.U g ∅)).toMeasure) ≤ 2/N^K * twoPoint ν (y.val-x.val) := by
  simpa only [Finset.empty_union] using t.avoid g hβ hν he hc

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power
end
