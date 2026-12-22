module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Outer

/-! Keep the outer box at the original inner width. Every leg to the
inner window then has axial cost between g(s) and g(s+(4L+3)R).
The secant constant does not depend on s. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open MeasureTheory Threshold Bridge
open Encounter (cube cube_card mem_cube)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def terminal (L R s : ℕ) : Finset Site :=
  cube (Pi.single 0 (↑(s+L*R:ℕ):ℤ)) R

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {L s R : ℕ} {x z : Site} {d : ℝ}

theorem terminal_card (L R s : ℕ) : (terminal L R s).card = R^3 := cube_card _ _

theorem terminal_axis (hx : x ∈ terminal L R s) : (s:ℤ) + ↑(L*R) ≤ x 0 := by
  simpa only [Pi.single_eq_same,Nat.cast_add] using (mem_cube.mp hx 0).1

theorem terminal_box (L R s : ℕ) : terminal L R s ⊆ box (s + L*R + R) := by
  intro x hx
  rw [box_mem_iff]
  intro j
  have h := mem_cube.mp hx j
  simp only [Pi.single_apply] at h
  split at h <;> omega

theorem terminal_distance (hx : x ∈ terminal L R s) (hz : z ∈ box (L*R)) :
    (s:ℝ) ≤ ‖x-z‖ ∧ (∑ i, ((x-z) i).natAbs) ≤ s+(4*L+3)*R := by
  have hm := (box_mem_iff _ _).mp hz
  have h₀ := mem_cube.mp hx 0
  have h₁ := mem_cube.mp hx 1
  have h₂ := mem_cube.mp hx 2
  have hz₀ := hm 0
  have hz₁ := hm 1
  have hz₂ := hm 2
  simp only [Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)] at h₀ h₁ h₂
  constructor
  · apply norm_of_coord
    rw [Pi.sub_apply]
    omega
  · rw [add_mul,mul_assoc 4]
    simp only [Fin.sum_univ_three,Pi.sub_apply]
    omega

theorem terminal_bounds (hν : IsFreeBoundaryState betaChi ν)
    (ht : d * axial ν s ≤ axial ν (s+(4*L+3)*R))
    (hx : x ∈ terminal L R s) (hz : z ∈ box (L*R)) :
    d * axial ν s ≤ twoPoint ν (x-z) ∧ twoPoint ν (x-z) ≤ axial ν s :=
  ⟨ht.trans (Charge.twoPoint_axis_le hν (terminal_distance hx hz).2),
    twoPoint_le_axial_of_norm hν (terminal_distance hx hz).1⟩

theorem terminal_lower (hν : IsFreeBoundaryState betaChi ν)
    (ht : d * axial ν s ≤ axial ν (s+(4*L+3)*R)) (hx : x ∈ terminal L R s) :
    d * axial ν s ≤ twoPoint ν x := by
  simpa only [sub_zero] using
    (terminal_bounds hν ht hx (show (0:Site) ∈ box (L*R) by rw [Critical.mem_box_norm,norm_zero]; positivity)).1

theorem terminal_mirror (hν : IsFreeBoundaryState betaChi ν) {y : Site}
    (hx : x ∈ terminal L R s) (hy : y ∈ terminal L R s) :
    fourPoint ν 0 0 x y ≤ 2 * Qualification.amplitude ν s * axial ν s := by
  rw [StatisticalMechanics.free_unique hν free_at_chi]
  exact Residence.mirror_bound 0 (by have := terminal_axis hx; omega)
    (by have := terminal_axis hy; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
