module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-!
# Covering a lattice cube by 125 translates

The five choices along each axis are spaced by twice the small radius.
The outer translates also cover the layer one step outside the large cube.
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Transport

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def center (r : ℕ) (k : Fin 3 → Fin 5) : Site :=
  fun i => ((k i).val * 2 - 4 : ℤ) * r

theorem center_mem (r : ℕ) (k : Fin 3 → Fin 5) : center r k ∈ box (4*r) := by
  rw [box_mem_iff]
  intro i
  unfold center
  generalize k i = j
  fin_cases j <;> norm_num <;> omega

private theorem coordinate {r : ℕ} (hr : 1 ≤ r) {z : ℤ}
    (hz : -((4*r+1 : ℕ) : ℤ) ≤ z ∧ z ≤ ((4*r+1 : ℕ) : ℤ)) :
    ∃ j : Fin 5, -(r : ℤ) ≤ z - (j.val * 2 - 4 : ℤ) * r ∧
      z - (j.val * 2 - 4 : ℤ) * r ≤ r := by
  by_cases h₀ : z ≤ -3 * (r : ℤ)
  · use 0
    norm_num
    omega
  by_cases h₁ : z ≤ -(r : ℤ)
  · use 1
    norm_num
    omega
  by_cases h₂ : z ≤ (r : ℤ)
  · use 2
    norm_num
    omega
  by_cases h₃ : z ≤ 3 * (r : ℤ)
  · use 3
    norm_num
    omega
  use 4
  norm_num
  omega

theorem exists_center {r : ℕ} (hr : 1 ≤ r) {x : Site} (hx : x ∈ box (4*r+1)) :
    ∃ k : Fin 3 → Fin 5, x - center r k ∈ box r := by
  choose k hk using fun i => coordinate hr ((box_mem_iff _ _).mp hx i)
  exact ⟨k,(box_mem_iff _ _).mpr hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Transport
end
