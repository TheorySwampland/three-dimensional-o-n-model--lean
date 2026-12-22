module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Grid.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import Mathlib.Tactic.Ring

/-! Two axis-aligned subcubes of thick shells. Their equal
cardinalities match the volume factor in the third-moment bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

open Encounter (cube mem_cube cube_card)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {B R : ℕ} {x y : Site}

def near (R : ℕ) := cube (Pi.single 0 (2 * (R : ℤ))) R

def far (B R : ℕ) := cube (Pi.single 0 ((↑(B*(5*R) : ℕ) : ℤ) + 4*R)) R

def extent (B : ℕ) := 5*B + 5

def shell (B R : ℕ) : Finset Site := near R ∪ far B R

theorem near_card (R : ℕ) : (near R).card = R^3 := cube_card _ _

theorem far_card (B R : ℕ) : (far B R).card = R^3 := cube_card _ _

theorem shell_card (B R : ℕ) : ((shell B R).card : ℝ) ≤ 2 * (R : ℝ)^3 := by
  have h := Finset.card_union_le (near R) (far B R)
  rw [near_card, far_card, ← two_mul] at h
  exact_mod_cast h

theorem near_l1 (hx : x ∈ near R) : (∑ i, (x i).natAbs) ≤ 5*R := by
  have h := mem_cube.mp hx
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)] at h₀ h₁ h₂
  rw [Fin.sum_univ_three]
  omega

theorem shell_le (hx : x ∈ shell B R) : R ≤ (x 0).natAbs := by
  rcases Finset.mem_union.mp hx with hx | hx
  · have h := mem_cube.mp hx 0
    rw [Pi.single_eq_same] at h
    omega
  · have h := mem_cube.mp hx 0
    rw [Pi.single_eq_same] at h
    omega

theorem shell_subset (B R : ℕ) : shell B R ⊆ box (extent B * R) := by
  intro x hx
  have he : extent B * R = B*(5*R) + 5*R := by unfold extent; ring
  rw [he]
  apply (box_mem_iff _ _).mpr
  intro i
  rcases Finset.mem_union.mp hx with hx | hx
  · have h := mem_cube.mp hx i
    simp only [Pi.single_apply] at h
    split at h <;> omega
  · have h := mem_cube.mp hx i
    simp only [Pi.single_apply] at h
    split at h <;> omega

theorem cross (hx : x ∈ near R) (hy : y ∈ far B R) :
    B*(5*R)+R ≤ ((y-x) 0).natAbs ∧
      (∑ i, ((y-x) i).natAbs) ≤ 6 * extent B * R := by
  constructor
  · have h₁ := mem_cube.mp hx 0
    have h₂ := mem_cube.mp hy 0
    rw [Pi.single_eq_same] at h₁ h₂
    rw [Pi.sub_apply]
    omega
  · have h₁ := (box_mem_iff _ _).mp (shell_subset B R (Finset.mem_union_left _ hx))
    have h₂ := (box_mem_iff _ _).mp (shell_subset B R (Finset.mem_union_right _ hy))
    rw [Nat.mul_assoc, show 6 * (extent B * R) = 3 * (2 * (extent B * R)) by omega]
    apply Charge.Cube.l1_le
    apply (box_mem_iff _ _).mpr
    intro i
    rw [Pi.sub_apply]
    specialize h₁ i
    specialize h₂ i
    omega

theorem cross_magnetic (hν : IsFreeBoundaryState betaChi ν)
    (hpos : ∀ x : Site, Threshold.axial ν (∑ i, (x i).natAbs) ≤ twoPoint ν x)
    (hdrop : 8 * Threshold.axial ν (B*(5*R)) ≤ Threshold.axial ν (5*R))
    (hx : x ∈ near R) (hy : y ∈ far B R) :
    8 * twoPoint ν (y-x) ≤ twoPoint ν x := by
  have h := (Threshold.twoPoint_le_axial hν (y-x) 0).trans
    (Threshold.axial_antitone hν ((Nat.le_add_right _ _).trans (cross hx hy).1))
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
    (hdrop.trans ((Threshold.axial_antitone hν (near_l1 hx)).trans (hpos x)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
