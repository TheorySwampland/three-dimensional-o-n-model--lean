module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Stopping
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower

/-! The lattice windows are translates of one fixed sampling set.
Their overlap bound remains valid after discarding any collection
of sites at the common stopping time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Scaling.Thermal.Length Critical StatisticalMechanics.PhaseDiagram

def tile (t : ℕ) (z : Site) : Finset Site :=
  (box (3*t)).map (Equiv.addRight z).toEmbedding

variable {s t B : ℕ} {z i : Site}

theorem mem_tile : i ∈ tile t z ↔ i-z ∈ box (3*t) := by
  rw [tile,Finset.mem_map]
  exact ⟨fun ⟨a,ha,h⟩ => by rw [← h]; simpa using ha,
    fun h => ⟨i-z,h,sub_add_cancel i z⟩⟩

theorem tile_card (t : ℕ) (z : Site) : (tile t z).card = (box (3*t)).card :=
  Finset.card_map _

theorem tile_size (ht : 1 ≤ t) :
    (t:ℝ)^3 ≤ (box (3*t)).card ∧ ((box (3*t)).card:ℝ) ≤ 343 * (t:ℝ)^3 := by
  refine ⟨?_,?_⟩
  · exact_mod_cast (Nat.pow_le_pow_left (by omega : t ≤ 3*t) 3).trans (cube_le_card_box _)
  have h := StatisticalMechanics.Stiffness.Compact.box_card_le 3 ht
  norm_num at h
  exact h

theorem tile_room (hB : 6 ≤ B) (hs : 6*t ≤ s) (hz : z ∈ box (2*s)) (hi : i ∈ tile t z) :
    ‖i‖ + (↑(s/B : ℕ):ℝ) ≤ 3*(s:ℝ) := by
  have he : s/B ≤ s/6 := Nat.div_le_div_left hB (by decide : 0 < 6)
  have hr : 3*t + 2*s + s/B ≤ 3*s := by
    omega
  have h := (norm_le_norm_sub_add i z).trans
    (add_le_add (mem_box_norm.mp (mem_tile.mp hi)) (mem_box_norm.mp hz))
  refine (add_le_add_left h _).trans ?_
  exact_mod_cast hr

theorem tile_subset (hs : 6*t ≤ s) (hz : z ∈ box (2*s)) : tile t z ⊆ box (3*s) := by
  intro i hi
  rw [mem_box_norm,Nat.cast_mul,Nat.cast_ofNat]
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (tile_room (le_refl 6) hs hz hi)

theorem tile_load {Z : Finset Site} {U : Site → Finset Site} {w : Site → ℝ}
    (hu : ∀ z ∈ Z, U z ⊆ tile t z)
    (hw : ∀ z ∈ Z, w z ≤ ((box (3*t)).card:ℝ)⁻¹) (i : Site) :
    load Z U w i ≤ 1 := by
  rw [load, ← Finset.sum_filter]
  have he : (∑ _ ∈ box (3*t), ((box (3*t)).card:ℝ)⁻¹) ≤ 1 := by
    have hp : 0 < ((box (3*t)).card:ℝ) := by rw [Pressure.box_card]; positivity
    rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  refine le_trans ?_ he
  refine Finset.sum_le_sum_of_injOn (fun z => i-z)
    (fun _ _ _ _ h => sub_right_inj.mp h) ?_
    (fun z hz => hw z (Finset.mem_filter.mp hz).1) (fun _ _ _ => by positivity)
  refine Finset.image_subset_iff.mpr fun z hz => mem_tile.mp ?_
  exact hu z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
