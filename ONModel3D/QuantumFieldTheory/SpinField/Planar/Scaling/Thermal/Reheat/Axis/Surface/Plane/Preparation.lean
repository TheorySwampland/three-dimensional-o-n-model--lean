module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Approximate

/-! Exact finite-matrix representatives of a total family in the
physical vacuum sector. Each heat gap is fixed before the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra
open Light.Plane (nested nested_le count Framed)

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

include hW ht in
set_option maxHeartbeats 800000 in
theorem insert_finite {s : ℝ} (hs : 0 < s) {P : Light.Patch} {X : operators Wave.Layer}
    (hP : Framed (nested U W) t P) (hX : Wave.On (nested U W) P X) (ξ : sections (family b)) :
    ∃ T : operators (family b), FiniteReading b t T ∧
      vector U (act (wholePower b (count t s)) (act T ξ)) =
        operator U (wholePower b (count t s))
          (operator U (Edge.genuine b W X) (vector U ξ)) := by
  obtain ⟨C,hC⟩ := X.property
  have hk : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hK (p : Index) : ‖X.val p‖ ≤ max C 1 := (hC p).trans (le_max_left _ _)
  obtain ⟨T,hT,he⟩ := select_reading b hW ht hP hX ξ
    (fun i _ hi _ hε => Edge.fixed_after_step (b i) hW hi hK (ξ.val i) hε) hk
  refine ⟨T,hT,?_⟩
  rw [operator_vector,operator_vector]
  exact replace_after_step b ht hs (act T ξ) (act (Edge.genuine b W X) ξ) he

set_option maxHeartbeats 800000 in
theorem prepared_discrete {x : Hilbert b (nested_le U hW) ht}
    (hx : Prepared b (nested_le U hW) ht x) :
    ∃ ξ, Discrete b t ξ ∧ vector U ξ = toWhole b hW ht x := by
  induction hx with
  | vacuum =>
    exact ⟨vacuum b,.vacuum,(toWhole_origin b hW ht).symm⟩
  | delay hx hs ih =>
    obtain ⟨ξ,hξ,he⟩ := ih
    refine ⟨_,.delay hξ hs,?_⟩
    rw [toWhole_heat b hW ht hs,← he,operator_vector]
  | insert hx hs hP hX ih =>
    obtain ⟨ξ,hξ,he⟩ := ih
    obtain ⟨T,hT,h⟩ := insert_finite b hW ht hs hP hX ξ
    refine ⟨_,.insert hξ hs hT,?_⟩
    rw [toWhole_observe_heat b hW ht hs hP hX,← he]
    exact h

theorem discrete_total :
    (Submodule.span ℂ {x : Hilbert b (nested_le U hW) ht |
      ∃ ξ, Discrete b t ξ ∧ vector U ξ = toWhole b hW ht x}).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← prepared_total b (nested_le U hW) ht]
  exact Submodule.topologicalClosure_mono
    (Submodule.span_mono fun _ hx => prepared_discrete b hW ht hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
