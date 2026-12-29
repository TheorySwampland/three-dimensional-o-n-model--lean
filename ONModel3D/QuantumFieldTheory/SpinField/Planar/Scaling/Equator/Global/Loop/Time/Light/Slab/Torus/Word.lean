module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.Reading

/-! Periodic integrals of actual time-translated matrix entries converge
to the infinite-volume integrals of the same words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram CenterPlane
open NonGaussian (betaChi)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Recovery.Plane.Sheet.Mirror (Gate)
open Recovery.Plane.Sheet.Mirror.Time (Bounded)
open Recovery.Plane.Sheet.Mirror.Block (value value_measurable value_bound)
open scoped Topology BigOperators

local notation "Config" => SpinConfiguration 2
local notation "timeShift" => Recovery.Plane.Sheet.Mirror.Time.translate

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
  (p : ∀ i, Site →+ G i) (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site))

include hν hp in
theorem finite_integral {F : Config → ℂ} (hF : Measurable F)
    (hc : ∀ᵐ σ ∂ν.toMeasure, ContinuousAt F σ) {C : ℝ} (hb : ∀ σ, ‖F σ‖ ≤ C) :
    Tendsto (fun i => ∫ η, F (extendPeriod (p i) η) ∂(torusLaw 2 betaChi (p i)).toMeasure)
      l (𝓝 (∫ σ, F σ ∂ν.toMeasure)) := by
  refine (Torus.integral hν p hp hF hc hb).congr fun i => ?_
  rw [torusState,periodLaw,ProbabilityMeasure.toMeasure_map]
  exact integral_map (continuous_extendPeriod 2 (p i)).measurable.aemeasurable hF.aestronglyMeasurable

include hν hp in
theorem gate_word {α : Type*} (s : Finset α) (b : α → Finset Bit) (x y : ∀ j, Row (b j))
    (A : ∀ j, Gate (x j) (y j)) (t : α → ℤ) :
    Tendsto (fun i => ∫ η, (∏ j ∈ s, timeShift (t j) (value (A j)) (extendPeriod (p i) η))
      ∂(torusLaw 2 betaChi (p i)).toMeasure) l
      (𝓝 (∫ σ, (∏ j ∈ s, timeShift (t j) (value (A j)) σ) ∂ν.toMeasure)) := by
  classical
  let F (j : α) := timeShift (t j) (value (A j))
  have hF (j : α) : Measurable (F j) :=
    ((value_measurable (A j)).mono (observed_le 2 _) le_rfl).comp (continuous_shift _).measurable
  have hbF (j : α) : Bounded (F j) := (value_bound (A j)).comp _
  have h (S : Finset α) : Measurable (fun σ => ∏ j ∈ S, F j σ) ∧
      Bounded (fun σ => ∏ j ∈ S, F j σ) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨measurable_const,⟨1,by simp⟩⟩
    | insert j S hj ih =>
      simp only [Finset.prod_insert hj]
      exact ⟨(hF j).mul ih.1,(hbF j).mul ih.2⟩
  obtain ⟨hm,C,hC⟩ := h s
  exact finite_integral hν p hp hm
    (ae_continuousAt_word hν s t (fun j => value (A j)) (fun j _ => gate_continuousAt hν (A j))) hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus
end
