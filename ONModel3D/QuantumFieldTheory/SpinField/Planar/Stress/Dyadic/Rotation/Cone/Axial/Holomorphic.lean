module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Mean
public import NonzeroQFT.RegularityPropagation

/-! Integrating holomorphic extensions over a compact transverse
frequency set. Local bounds come from continuity on products of
closed balls with the chosen compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

open Metric
open Harmonic (angles)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (differentiableOn_integral_of_bounded_holomorphic)

variable {U : Set ℂ} {P : Set ℝ} {G : ℂ → ℝ → ℂ}

def filtered (P : Set ℝ) (G : ℂ → ℝ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  ((fun x : ℝ => 4*x) ⁻¹' P).indicator (fun y => G z (4*y)) x

theorem filtered_measurable (hP : IsCompact P)
    (hc : ContinuousOn (Function.uncurry G) (U ×ˢ P)) {z : ℂ} (hz : z ∈ U) :
    AEStronglyMeasurable (filtered P G z) angles := by
  have hs : Continuous (fun x : ℝ => 4*x) := by fun_prop
  have hm := hP.measurableSet.preimage hs.measurable
  refine (aestronglyMeasurable_indicator_iff hm).mpr ?_
  have ht : ContinuousOn (fun x : ℝ => G z (4*x)) ((fun x : ℝ => 4*x) ⁻¹' P) :=
    hc.comp (f := fun x => (z,4*x)) (continuous_const.prodMk hs).continuousOn
      fun _ hx => ⟨hz,hx⟩
  exact ht.aestronglyMeasurable hm

theorem filtered_diff (hd : ∀ p ∈ P, DifferentiableOn ℂ (fun z => G z p) U)
    (x : ℝ) : DifferentiableOn ℂ (fun z => filtered P G z x) U := by
  by_cases hx : (4:ℝ)*x ∈ P
  · simp only [filtered, Set.indicator_of_mem (show x ∈ (fun u : ℝ => 4*u) ⁻¹' P from hx)]
    exact hd _ hx
  simp only [filtered, Set.indicator_of_notMem (show x ∉ (fun u : ℝ => 4*u) ⁻¹' P from hx)]
  exact differentiableOn_const _

theorem filtered_integral (hu : IsOpen U) (hP : IsCompact P)
    (hc : ContinuousOn (Function.uncurry G) (U ×ˢ P))
    (hd : ∀ p ∈ P, DifferentiableOn ℂ (fun z => G z p) U) :
    DifferentiableOn ℂ (fun z => ∫ x, filtered P G z x ∂angles) U := by
  intro z hz
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hz)
  have hsub : closedBall z r ×ˢ P ⊆ U ×ˢ P := fun _ h => ⟨hs h.1,h.2⟩
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z r).prod hP).exists_bound_of_continuousOn
    (hc.mono hsub)
  have hball : ball z r ⊆ U := ball_subset_closedBall.trans hs
  have he : DifferentiableOn ℂ (fun v => ∫ x, filtered P G v x ∂angles) (ball z r) := by
    refine differentiableOn_integral_of_bounded_holomorphic (H := filtered P G) isOpen_ball
      (B := max C 0) (fun x => (filtered_diff hd x).mono hball)
      (fun _ hv => filtered_measurable hP hc (hball hv)) ?_
    intro v hv x
    by_cases hx : x ∈ (fun u : ℝ => 4*u) ⁻¹' P
    · rw [filtered, Set.indicator_of_mem hx]
      exact (hC (v,4*x) ⟨ball_subset_closedBall hv, hx⟩).trans (le_max_left _ _)
    rw [filtered, Set.indicator_of_notMem hx, norm_zero]
    exact le_max_right _ _
  exact (he.differentiableAt (ball_mem_nhds z hr)).differentiableWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial
end
