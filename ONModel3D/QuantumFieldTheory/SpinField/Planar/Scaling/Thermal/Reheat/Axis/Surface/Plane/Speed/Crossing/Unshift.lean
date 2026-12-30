module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Preparation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.Unshift

/-! Cancel independent remote shifts on the discrete physical core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra
open Light.Plane (count speed speed_pos speed_limit rowOn Framed nested nested_le)

open Cone
open Recovery.Plane.Cone.Ray (Beyond)
open Lower.Crossing (total_image coefficients_of_total)

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {t : ℕ → ℝ} (τ : ℕ → Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)

local notation "H" => Hilbert τ (nested_le U hW) ht
local notation "J" => toWhole τ hW ht

theorem unshift_discrete (i : Fin 2) (b : Bool) (B : Ray.Ambient τ U →L[ℂ] Ray.Ambient τ U)
    (h : ∀ ξ η : sections (family τ), Discrete τ t ξ → Discrete τ t η →
      ∃ C : ℝ, ∀ p q : ℕ → ℕ, Beyond U t C p → Beyond U t C q →
        inner ℂ (vector U (Position.travel τ i b p ξ))
          (B (vector U (Position.travel τ i b q η))) = 0) (x y : H) :
    inner ℂ (J x) (B (J y)) = 0 := by
  let S : Set H := {z | ∃ ξ, Discrete τ t ξ ∧ vector U ξ = J z}
  let A := time τ (nested_le U hW) ht (((1 : ℝ) : ℂ) * Complex.I)
  let D := wholePower τ (count t 1)
  have hd (z : H) (χ : sections (family τ)) (he : vector U χ = J z) :
      vector U (act D χ) = J (A z) := by
    dsimp only [A, D]
    rw [toWhole_heat τ hW ht (s := 1) one_pos, ← he, operator_vector]
  have htests : ∀ u ∈ A '' S, ∀ v ∈ A '' S, inner ℂ (J u) (B (J v)) = 0 := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨ξ, hξ, heξ⟩ := hu
    obtain ⟨η, hη, heη⟩ := hv
    apply Ray.heated τ i b ht hW (r := 1) one_pos u v
    obtain ⟨C, hC⟩ := h (act D ξ) (act D η) (hξ.delay (s := 1) one_pos) (hη.delay (s := 1) one_pos)
    refine ⟨C, fun p q hp hq => ?_⟩
    change inner ℂ (Ray.move τ U i b p (J (A u))) (B (Ray.move τ U i b q (J (A v)))) = 0
    rw [← hd u ξ heξ, ← hd v η heη, Position.move_vector, Position.move_vector]
    exact hC p q hp hq
  have hspan : (Submodule.span ℂ (A '' S)).topologicalClosure = ⊤ :=
    total_image A (time_dense τ (nested_le U hW) ht (s := 1) one_pos) (discrete_total τ hW ht)
  exact coefficients_of_total (J).toContinuousLinearMap B hspan htests x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing
end
