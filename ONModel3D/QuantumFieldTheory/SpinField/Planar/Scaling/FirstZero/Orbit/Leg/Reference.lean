module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Reference.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Allow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Reference

/-! The unit point has the same response on each sample. Fix the
wall separating it from the origin before choosing the window width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision QFTInfra.Foundation
open Return (Tail)
open Pole (base base_pos base_le)

variable {U : Tail} {ν : State} {z : UnitFn} {S : LatticeFamily} {μ : FieldLaw 2}
    {Δ H R ε : ℝ} {y : Point 2} {d : ℕ}

theorem reference_response (hy : Pole.Unit Δ y) (h : Sample ν S z μ Δ U) :
    response U ν z Δ (1/2) [0] [] [] [y] = base Δ := by
  rw [response_one U h.toRegular h.grid, List.nil_append, joint_pair h hy.ne_zero.symm,
    hy.kernel, base]

theorem reference_source (hy : Pole.Unit Δ y) (h : Sample ν S z μ Δ U)
    (hH : 0 < H) (hH' : H ≤ 1/2) (hd : 4 ≤ d) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ Source U ν z Δ H R ζ ε (1/2) d [] [y] (base Δ) := by
  obtain ⟨w, hx, hw⟩ := hy.wall
  have hs : ∀ x ∈ [] ++ [y], 0 < w.gap x := by simpa using hw
  have hr : |response U ν z Δ (1/2) [0] [] [] [y]| ≤ R := by
    rw [reference_response hy h, abs_of_pos (base_pos _)]
    exact (base_le (by linarith only [h.lower] : 0 < Δ)).trans hR
  simpa only [reference_response hy h] using source (hy.admits hH hH' hd) h hx hs hr hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
