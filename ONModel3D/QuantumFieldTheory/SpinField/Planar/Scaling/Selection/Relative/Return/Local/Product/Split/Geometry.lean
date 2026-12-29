module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The early shells leave room for the entire far group. A group with
comparable center distances that meets this threshold fits wholly
inside each late shell. Both shell families stay inside the common
observation box. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical StatisticalMechanics Meet.Reading.Orbit.Insertion
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

def slotCount (K d : ℕ) : ℕ := 4*(K*(d+2)+d+1)

private def earlyIndex (K d : ℕ) : Fin (d+1) ↪ Fin (slotCount K d+1) where
  toFun i := ⟨i.val,by unfold slotCount; omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (@Fin.val (slotCount K d+1)) h)

private def lateIndex (K d : ℕ) : Fin (d+1) ↪ Fin (slotCount K d+1) where
  toFun i := ⟨K*(d+2)+i.val,by unfold slotCount; omega⟩
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (slotCount K d+1)) h))

def earlySlots (K d : ℕ) := Finset.univ.map (earlyIndex K d)

def lateSlots (K d : ℕ) := Finset.univ.map (lateIndex K d)

theorem earlySlots_card (K d : ℕ) : d < (earlySlots K d).card := by simp [earlySlots]

theorem lateSlots_card (K d : ℕ) : d < (lateSlots K d).card := by simp [lateSlots]

private theorem early_le {K d : ℕ} {i : Fin (slotCount K d+1)} (hi : i ∈ earlySlots K d) :
    i.val ≤ d := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact Nat.le_of_lt_succ j.isLt

private theorem late_range {K d : ℕ} {i : Fin (slotCount K d+1)} (hi : i ∈ lateSlots K d) :
    K*(d+2) ≤ i.val ∧ i.val ≤ K*(d+2)+d := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) _⟩

theorem earlySlots_early {K d : ℕ} {i : Fin (slotCount K d+1)} (hi : i ∈ earlySlots K d) :
    Early i := by
  have h := early_le hi
  unfold Early slotCount
  omega

theorem lateSlots_early {K d : ℕ} {i : Fin (slotCount K d+1)} (hi : i ∈ lateSlots K d) :
    Early i := by
  have h := (late_range hi).2
  unfold Early slotCount
  omega

def threshold (r K d n : ℕ) : ℕ := combine ((6*d+6)*Geometry.scale (slotCount K d) n) r

theorem group_far {r K d n : ℕ} {x : Site} {i : Fin (slotCount K d+1)}
    (hi : i ∈ earlySlots K d) (hx : (threshold r K d n : ℝ) < ‖x‖) :
    ∃ N, move x (box (Geometry.scale (slotCount K d) n)) ⊆
      box N \ box (combine (Geometry.far i n) r) := by
  obtain ⟨N,hN⟩ := exists_nat_ge ‖x‖
  refine ⟨N + Geometry.scale (slotCount K d) n,fun y hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  change x+z ∈ box _ \ box _
  refine Finset.mem_sdiff.mpr ⟨mem_box_norm.mpr ?_,fun hy' => hx.not_ge ?_⟩
  · rw [Nat.cast_add]
    exact (norm_add_le ..).trans (add_le_add hN (mem_box_norm.mp hz))
  have hi' := early_le hi
  calc
    ‖x‖ = ‖x+z-z‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖x+z‖ + ‖z‖ := norm_sub_le _ _
    _ ≤ (combine (Geometry.far i n) r:ℝ) + Geometry.scale (slotCount K d) n :=
      add_le_add (mem_box_norm.mp hy') (mem_box_norm.mp hz)
    _ ≤ threshold r K d n := Variation.margin r (a := 6*i.val+5) (b := 6*d+6) (by omega)

theorem group_near {r K d n : ℕ} {x : Site} {i : Fin (slotCount K d+1)}
    (hi : i ∈ lateSlots K d) (hs : 0 < Geometry.scale (slotCount K d) n)
    (hx : ‖x‖ ≤ (K:ℝ)*threshold r K d n) :
    move x (box (Geometry.scale (slotCount K d) n)) ⊆ innerBox r i n := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  change x+z ∈ box _
  let s := Geometry.scale (slotCount K d) n
  have hw : 1 ≤ width r := width_pos r
  have hr : r ≤ s*width r := by
    have hrw : r ≤ width r := by unfold width; omega
    exact hrw.trans (Nat.le_mul_of_pos_left _ hs)
  have hs' : s ≤ s*width r := Nat.le_mul_of_pos_right _ hw
  have hi' := (late_range hi).1
  have hcoef : K*(6*d+6)+(K+1) ≤ 6*i.val+4 := by
    have h := Nat.mul_le_mul_left 6 hi'
    have he : 6*(K*(d+2)) = K*(6*d+6)+6*K := by ring
    rw [he] at h
    omega
  have hbudget : K*threshold r K d n+s ≤ combine ((6*i.val+4)*s) r := by
    unfold threshold combine
    change K*((6*d+6)*s*width r+r)+s ≤ (6*i.val+4)*s*width r+r
    calc
      _ = K*(6*d+6)*(s*width r)+(K*r+s) := by ring
      _ ≤ (K*(6*d+6)+(K+1))*(s*width r) := by
        rw [Nat.add_mul,Nat.add_mul,one_mul]
        exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ hr) hs') _
      _ ≤ _ := (Nat.mul_le_mul_right _ hcoef).trans (by rw [mul_assoc]; omega)
  apply mem_box_norm.mpr
  refine (norm_add_le ..).trans ((add_le_add hx (mem_box_norm.mp hz)).trans ?_)
  exact_mod_cast hbudget

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
