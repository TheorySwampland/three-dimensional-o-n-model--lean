module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Shape
import Mathlib.Tactic.Linarith

/-! # Location of a missing shell

In the horizontal coordinate measured into the wing, a shell
occupies exactly the indicated half-open interval outside the disk.
Its vertical depth is quadratic in its scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side}

def along : Side → ℂ → ℝ
  | .west, z => -z.re
  | .east, z => z.re

theorem mem_tip :
    z ∈ tip d r l ↔ |z.im| < r ∧ chord r z.im ≤ along d z ∧ along d z < l*r := by
  cases d with
  | west =>
    rw [tip,along]
    constructor
    · intro h
      obtain ⟨hy,hx,hc,_⟩ := first_geometry h
      exact ⟨hy,by linarith only [hc],by linarith only [hx]⟩
    rintro ⟨hy,hc,hx⟩
    have hp := chord_pos hy
    refine ⟨⟨⟨hy,?_,?_⟩,fun h => ?_⟩,fun h => ?_⟩
    · linarith only [hp,hx]
    · linarith only [hp,hc]
    · linarith only [h.2.1,hc]
    exact (not_le_of_gt (show -(l*r) < z.re by linarith only [hx])) h.2
  | east =>
    rw [tip,along]
    constructor
    · intro h
      obtain ⟨hy,hx,hc,_⟩ := last_geometry h
      exact ⟨hy,hc,hx⟩
    rintro ⟨hy,hc,hx⟩
    have hp := chord_pos hy
    refine ⟨⟨⟨hy,?_,?_⟩,fun h => ?_⟩,fun h => (not_le_of_gt hx) h.2⟩
    · linarith only [hp,hc]
    · linarith only [hp,hx]
    · linarith only [h.2.2,hc]

theorem mem_shell :
    z ∈ shell d r l ↔ |z.im| < r ∧ chord r z.im ≤ along d z ∧
      along d z ∈ Ico (l/2*r) (l*r) := by
  rw [shell,Set.mem_sdiff,mem_tip,mem_tip]
  constructor
  · rintro ⟨⟨hy,hc,hx⟩,h⟩
    exact ⟨hy,hc,le_of_not_gt fun h' => h ⟨hy,hc,h'⟩,hx⟩
  rintro ⟨hy,hc,hx₁,hx₂⟩
  exact ⟨⟨hy,hc,hx₂⟩,fun h => (not_lt_of_ge hx₁) h.2.2⟩

theorem depth (hr : 0 < r) (hz : z ∈ tip d r l) : r - |z.im| < l^2*r := by
  cases d
  · exact first_depth hr hz
  · exact last_depth hr hz

theorem location (hr : 0 < r) (hz : z ∈ shell d r l) :
    along d z ∈ Ico (l/2*r) (l*r) ∧ r - |z.im| ∈ Ioo 0 (l^2*r) :=
  ⟨(mem_shell.mp hz).2.2, sub_pos.mpr (mem_shell.mp hz).1,depth hr hz.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
