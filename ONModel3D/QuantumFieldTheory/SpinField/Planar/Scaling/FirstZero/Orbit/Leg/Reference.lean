module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Reference.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Allow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Unit

/-! The unit point has the same response on each sample. Fix the
wall separating it from the origin before choosing the window width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision QFTInfra.Foundation
open Return (Tail)
open Pole (base)

variable {U : Tail} {ν : State} {z : UnitFn} {S : LatticeFamily} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ H R ε : ℝ} {y : Point 2} {d : ℕ}

theorem reference_response_at (hy : UnitAt Γ y) (h : SampleAt ν S z μ Γ U) :
    responseAt U ν z Γ (1/2) [0] [] [] [y] = baseAt Γ := by
  rw [response_one_at U h.toSeparatedBound Γ, List.nil_append, h.joint_pair hy.ne_zero.symm,
    hy.kernel, baseAt]

theorem reference_source_at (hy : UnitAt Γ y) (h : SampleAt ν S z μ Γ U)
    (hH : 0 < H) (hH' : H ≤ 1/2) (hd : 4 ≤ d) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ SourceAt U ν z Γ H R ζ ε (1/2) d [] [y] (baseAt Γ) := by
  obtain ⟨w, hx, hw⟩ := hy.wall
  have hs : ∀ x ∈ [] ++ [y], 0 < w.gap x := by simpa using hw
  have hr : |responseAt U ν z Γ (1/2) [0] [] [] [y]| ≤ R := by
    rw [reference_response_at hy h, abs_of_pos (base_pos_at Γ)]
    exact (base_le_at h).trans hR
  simpa only [reference_response_at hy h] using source_at (hy.admits hH hH' hd) h hx hs hr hε

theorem reference_response (hy : Pole.Unit Δ y) (h : Sample ν S z μ Δ U) :
    response U ν z Δ (1/2) [0] [] [] [y] = base Δ :=
  reference_response_at (general_unit hy) h.general

theorem reference_source (hy : Pole.Unit Δ y) (h : Sample ν S z μ Δ U)
    (hH : 0 < H) (hH' : H ≤ 1/2) (hd : 4 ≤ d) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ Source U ν z Δ H R ζ ε (1/2) d [] [y] (base Δ) :=
  reference_source_at (general_unit hy) h.general hH hH' hd hR hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
