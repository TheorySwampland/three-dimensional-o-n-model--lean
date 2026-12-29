module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Approximate

/-! # Density of exact whole-plane finite-matrix preparations with positive heat gaps -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}

open Ultra Complex

variable (hν : IsFreeBoundaryState betaChi ν)
  {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
  (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
  {t : ℕ → ℝ} (ht : Tendsto t U atTop)

include hW ht in
set_option maxHeartbeats 800000 in
theorem insert_finite {s : ℝ} (hs : 0 < s) {P : Patch} {X : operators Wave.Layer}
    (hP : Framed (nested U W) t P) (hX : Wave.On (nested U W) P X) (ξ : sections (family ν)) :
    ∃ T : operators (family ν), FiniteReading hν t T ∧
      vector U (act (wholePower (step hν) (step_norm hν) (count t s)) (act T ξ)) =
        operator U (wholePower (step hν) (step_norm hν) (count t s))
          (operator U (Edge.genuine ν W X) (vector U ξ)) := by
  obtain ⟨C,hC⟩ := X.property
  have hk : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hK (p : Index) : ‖X.val p‖ ≤ max C 1 := (hC p).trans (le_max_left _ _)
  obtain ⟨T,hT,he⟩ := select_reading hν hW ht hP hX ξ
    (fun i _ hi _ hε => Edge.fixed_after_step hν hW hi hK (ξ.val i) hε) hk
  refine ⟨T,hT,?_⟩
  rw [operator_vector,operator_vector]
  exact replace_after_step hν ht hs (act T ξ) (act (Edge.genuine ν W X) ξ) he

set_option maxHeartbeats 800000 in
theorem prepared_discrete {x : Hilbert hν (nested_le U hW) ht}
    (hx : Prepared hν (nested_le U hW) ht x) :
    ∃ ξ, Discrete hν t ξ ∧ vector U ξ = toWhole hν hW ht x := by
  induction hx with
  | vacuum =>
    exact ⟨vacuum ν,.vacuum,(toWhole_origin hν hW ht).symm⟩
  | delay hx hs ih =>
    obtain ⟨ξ,hξ,he⟩ := ih
    refine ⟨_,.delay hξ hs,?_⟩
    rw [toWhole_heat hν hW ht hs,← he,operator_vector]
  | insert hx hs hP hX ih =>
    obtain ⟨ξ,hξ,he⟩ := ih
    obtain ⟨T,hT,h⟩ := insert_finite hν hW ht hs hP hX ξ
    refine ⟨_,.insert hξ hs hT,?_⟩
    rw [toWhole_observe_heat hν hW ht hs hP hX,← he]
    exact h

theorem discrete_total :
    (Submodule.span ℂ {x : Hilbert hν (nested_le U hW) ht |
      ∃ ξ, Discrete hν t ξ ∧ vector U ξ = toWhole hν hW ht x}).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← prepared_total hν (nested_le U hW) ht]
  exact Submodule.topologicalClosure_mono
    (Submodule.span_mono fun _ hx => prepared_discrete hν hW ht hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
