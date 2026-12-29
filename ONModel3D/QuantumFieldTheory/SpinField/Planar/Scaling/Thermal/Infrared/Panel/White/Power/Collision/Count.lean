module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Containment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Count other sampled centers in one parent using the preselection blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Geometry
open Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
    (ω : t.Ω U) {a : ↥(t.B U)}

def collisionPeers (i : ℕ) (a : ↥(t.B U)) :=
  (t.selected ω).filter fun b => b ≠ a ∧
    t.parent (location t.r ω b) i = t.parent (location t.r ω a) i

private theorem parent_ratio_cube (x : ℝ) : (N^x / t.k)^3 ≤ N^(t.δ-3+3*x) := by
  have hn := t.size.base
  have h := t.size.side_cube.1
  rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr t.size.side_pos) 3)]
  have he : (N^x)^3 = N^(t.δ-3+3*x) * N^(3-t.δ) := by
    rw [← Real.rpow_add hn, ← Real.rpow_mul_natCast hn.le]
    congr 1
    push_cast
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn.le _)

theorem collisionPeers_card (i : ℕ) (ha : a ∈ t.selected ω) :
    ((t.collisionPeers ω i a).card : ℝ) ≤ 343 * N^(t.δ-3+3*t.height (i+1)) := by
  let T := t.collisionPeers ω i a
  rcases T.eq_empty_or_nonempty with h | ⟨b,hb⟩
  · have hn := t.size.base
    change (T.card:ℝ) ≤ _
    simp only [h, card_empty, Nat.cast_zero]
    positivity
  have hP {b : ↥(t.B U)} (hb : b ∈ T) :
      location t.r ω b ∈ t.parent (location t.r ω a) i :=
    (mem_filter.mp hb).2.2 ▸ t.center_mem (location t.r ω b) i
  have hK : t.r*t.k ≤ t.mesh i := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Geometry.separated t.size.positive t.size.side_pos ω (mem_filter.mp hb).1 ha
      (mem_filter.mp hb).2.1).le.trans (t.parent_distance _ (hP hb))
  let V := T.image (location t.r ω)
  have hV : V ⊆ move (location t.r ω a) (box (2*t.mesh i)) := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact Bridge.in_cube.mpr ((t.parent_distance _ (hP hb)).trans
      (Nat.cast_le.mpr (by omega)))
  have hT : T.card ≤ (blocks t.r t.k V).card := by
    refine card_le_card_of_injOn Subtype.val (fun b hb => ?_) Subtype.val_injective.injOn
    exact mem_image.mpr ⟨location t.r ω b, mem_image_of_mem _ hb,
      location_block t.size.positive t.size.side_pos ω b⟩
  have hM : (t.mesh i:ℝ) ≤ (t.r:ℝ)*N^(t.height (i+1)) := by
    rw [t.height_succ]
    exact (period_bounds _ t.size.one
      (add_nonneg (t.height_nonneg i) t.resolution.width.le)).2
  have hRatio : ((t.mesh i:ℝ)/t.r/t.k) ≤ N^(t.height (i+1))/t.k := by
    refine div_le_div_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr t.size.positive)).mpr ?_)
      (Nat.cast_nonneg _)
    simpa only [mul_comm] using hM
  calc
    _ ≤ ((blocks t.r t.k V).card:ℝ) := Nat.cast_le.mpr hT
    _ ≤ 343 * ((t.mesh i:ℝ)/t.r/t.k)^3 :=
      block_count t.size.positive t.size.side_pos hK hV
    _ ≤ 343 * (N^(t.height (i+1))/t.k)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio 3) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (t.parent_ratio_cube _) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
