module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Three.Axis

/-! The real field in the easy-plane graph of os/contraction.md, lines 142–166.
All sites use the same diameter, so the chord offset vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three

open QuantumFieldTheory.SpinField.Critical.Charge
open Needle Multi

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {T : Type} [AddCommGroup T] [Fintype T]

def graph (hβ : 0 ≤ β) (π : Site →+ T) (a : Residual i j) : EasyPlane T (T × Fin 3) :=
  chordGraph hβ π (fun _ => axisChord a)

theorem offset_axisChord (β : ℝ) (π : Site →+ T) (a : Residual i j) :
    offset β π (fun _ => axisChord a) = 0 := by
  simp [offset, axisChord]

theorem weight_along (h : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T) (a : Residual i j)
    (ω : T → Rotor) :
    torusWeight β π (alongSpin h (fun _ => axisChord a) ω) = (graph hβ π a).weight ω := by
  rw [weight_alongSpin h hβ, offset_axisChord, Real.exp_zero, one_mul]
  rfl

theorem field_along (h : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T) (a : Residual i j)
    (W : T → ℝ → ℝ) (s t : ℝ) (ω : T → Rotor) :
    Real.exp (∑ u, ((s * Real.sqrt t) * (alongSpin h (fun _ => axisChord a) ω u).val i +
      W u ((alongSpin h (fun _ => axisChord a) ω u).val a.val))) *
        torusWeight β π (alongSpin h (fun _ => axisChord a) ω) =
      (graph hβ π a).weight ω * Real.exp (∑ u,
        ((s * Real.sqrt t) * (complexSpin (ω u)).re + W u (1 - 2 * (ω u).1.val))) := by
  rw [weight_along h hβ, mul_comm]
  simp only [alongSpin, axisChord_coord, axisChord_height]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three
end
