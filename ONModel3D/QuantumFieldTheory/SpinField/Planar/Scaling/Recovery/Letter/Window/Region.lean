module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Definition

/-! The relevant three-neighborhood is always complete for sites
in the band. Its indexing is independent of the terminal radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Window

open StatisticalMechanics Critical
open Stress.Fixed.Construction.Mesh.Root
open Layer.Band (domain)

abbrev Near := ↥(box 3)

variable {v : Site} {n : ℕ}

theorem inside (hn : 4 ≤ n) (hv : v ∈ domain n) : move v (box 3) ⊆ box n := by
  intro x hx
  have ht := (Block.mem_move_box ..).mp hx
  have he : ‖v‖ ≤ ((n-4 : ℕ) : ℝ) := mem_box_norm.mp hv
  have hd := norm_sub_le_norm_sub_add_norm_sub x v 0
  rw [sub_zero,sub_zero] at hd
  rw [Nat.cast_sub hn,Nat.cast_ofNat] at he
  rw [Nat.cast_ofNat] at ht
  exact mem_box_norm.mpr (by linarith only [hd,ht,he])

def identify (hn : 4 ≤ n) (hv : v ∈ domain n) : Near ≃ ↥(Sensor.rows n v) :=
  (moveIndex v (box 3)).trans {
    toFun := fun i => ⟨⟨i.val,inside hn hv i.property⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩⟩
    invFun := fun i => ⟨i.val.val,by
      have h := Finset.mem_filter.mp i.property
      exact h.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

theorem identify_site (hn : 4 ≤ n) (hv : v ∈ domain n) (b : Near) :
    (identify hn hv b).val.val = v + b.val := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Window
end
