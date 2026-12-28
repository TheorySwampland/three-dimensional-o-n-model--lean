module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! The clipped common panel is affine in the chosen shell heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian Scaling.Equator.Window
open Ramp (Panel)
open Ramp.Shell (InBand Middle Motion)
open Stress.Fixed.Construction.Mesh.Height.Minimum (volume_cube mem_cube)
open Stress.Fixed.Construction.Mesh.Root.Block
open scoped ENNReal Classical

variable {m n r : ℕ} {L : ℝ} {T : Finset Site}
open Stress.Fixed.Construction.Mesh.Height.Minimum renaming cube → unitCube

theorem affine (r : ℕ) (L : ℝ) (p : Heights T n) (c : ↥T)
    {u : Fin n → ℝ} (hu : u ∈ unitCube (Fin n)) (i : Fin n)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (z : Site) :
    weight r L (Function.update p c (Function.update u i t)) z =
      weight r L (Function.update p c u) z + (t - u i) * slope c.val r L z i := by
  rw [← sub_eq_iff_eq_add', weight, weight, ← sum_sub_distrib, sum_eq_single c]
  · simp only [Function.update_self, ← sum_sub_distrib]
    rw [sum_eq_single i]
    · rw [Function.update_self, level_eq ht, level_eq (mem_cube.mp hu i), sub_mul]
    · intro j _ hj
      rw [Function.update_of_ne hj, sub_self]
    · simp
  · intro b _ hb
    simp only [Function.update_of_ne hb, sub_self]
  · simp

theorem middle {z c : Site} {i : Fin n} (h : Middle c r (Band.start i) (Band.stop i) z) :
    InBand c r (Band.start i) (Band.stop i) z ∧ z ∈ move c (box (2*r)) := by
  have hm : Band.mid c r false i z := by simpa [Band.mid, Band.unit] using h
  have he := Band.mid_main hm
  constructor
  · simpa [Band.main, Band.unit] using he
  have hx := (Band.main_bounds he).2
  simp [Band.unit] at hx
  have ha := mem_move (Λ := box (2*r)) c (z-c)
  rw [add_comm c, sub_add_cancel] at ha
  rw [ha, Critical.mem_box_norm]
  push_cast
  linarith only [hx, Nat.cast_nonneg (α := ℝ) r]

/-- Fixing every other center makes the common panel a permissible
motion for the remaining center, even when the cubes intersect. -/
theorem motion (hc : T.card ≤ m) (hL : 0 ≤ L) (r : ℕ) (p : Heights T n) (c : ↥T) :
    Motion (cap m n) L c.val r (@Band.start n) (@Band.stop n)
      (Screen.region T (2*r) ∩ move c.val (box (2*r))) (slope c.val r L)
      (fun u => Screen.clip (panel r L (Function.update p c u)) (move c.val (box (2*r)))) where
  support _ _ := rfl
  bound _ _ _ _ := weight_mem hc hL ..
  sign _ _ _ := (slope_mem hL ..).1
  fixed _ _ _ h := ite_eq_right h
  lower i z hz := by
    obtain ⟨hi,ha⟩ := middle hz
    refine ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨c.val,c.property,ha⟩,ha⟩,?_⟩
    rw [slope, ite_eq_left hi]
    exact div_le_self hL (cap_ge ..)
  affine _ hu i _ ht z _ := affine r L p c hu i ht z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height
end
