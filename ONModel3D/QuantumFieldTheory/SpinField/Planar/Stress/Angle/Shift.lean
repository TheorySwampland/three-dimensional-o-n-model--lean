module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Transport.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Translation of the response and cube membership. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open XY.Current (internalBonds mem_internal)

open Directional

def shiftEquiv (c : Site) {D Ω : Finset Site} (h : ∀ x : Site, x ∈ D ↔ x - c ∈ Ω) :
    ↥D ≃ ↥Ω := Equiv.subtypeEquiv (Equiv.subRight c) h

theorem shift_adjacent (x y c : Site) :
    y ∈ adjacent x ↔ y - c ∈ adjacent (x - c) := by
  rw [mem_adjacent, mem_adjacent]
  apply exists_congr
  intro i
  rw [show x - c + Pi.single i 1 = x + Pi.single i 1 - c by abel,
    show x - c - Pi.single i 1 = x - Pi.single i 1 - c by abel]
  simp

/-- A translated closed cube. -/
def cube (c : Site) (n : ℕ) : Finset Site :=
  (box n).map (Equiv.addRight c).toEmbedding

theorem mem_cube {x c : Site} {n : ℕ} : x ∈ cube c n ↔ x - c ∈ box n := by
  rw [cube, Finset.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    change y + c - c ∈ box n
    rwa [add_sub_cancel_right]
  · intro hx
    exact ⟨_,hx,sub_add_cancel x c⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
