module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Translate

/-! Each insertion is now a sum of actual local terms of radius
at most the square root of the region size. The adjustment at the
rim and the discarded spatial tails give a rapid moment error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}
    {L : Module.Dual ℝ (regular v.fixed)}
open Moment (size size_nonneg)
open Insertion (crop crop_supported)
local notation "X" => regular v.fixed
local notation "V" => table v.estimates L

open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)


open Insertion (Close)
open Insertion.Variation (local_size)
variable {f g : ℕ → regular v.fixed}

open StatisticalMechanics
open Meet.Restart.Layer (region shiftMap shiftMap_apply translate_norm finite_lp card_bound adjusted_close)
open Meet.Restart.Layer renaming adjusted → ball
open Insertion.Variation (moved_supported)
open Insertion (small_of_bounds)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)

def patch (v : Model Q Δ m A) (x : regular v.fixed) (D : ℕ) :=
  region v.fixed v.homogeneous (crop v.fixed (Nat.sqrt D) x) D

theorem patch_zero (v : Model Q Δ m A) (D : ℕ) : patch v 0 D = 0 := by
  have hz : crop v.fixed (Nat.sqrt D) 0 = 0 := Subtype.ext (map_zero _)
  simp [patch,region,hz]

theorem patch_supported (v : Model Q Δ m A) (x : regular v.fixed) (D : ℕ) :
    Supported (box (2*D)) (patch v x D) := by
  apply Supported.sum
  intro i hi
  refine (moved_supported v.fixed v.homogeneous i (Nat.sqrt D) x).mono ?_
  intro y hy
  rw [mem_box_norm] at hi ⊢
  rw [mem_move_box] at hy
  refine (norm_le_norm_sub_add y i).trans ((add_le_add hy hi).trans ?_)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (by have := Nat.sqrt_le_self D; omega)

theorem cropped (v : Model Q Δ m A) (x : regular v.fixed) (n k : ℕ)
    {p : ℕ} (hp : 2 ≤ p) :
    stageWeight k n * moment p (x - crop v.fixed (Nat.sqrt n) x) ≤
      size v.fixed (2*k+0) p x.val := by
  have hs : stageWeight k n ≤ stageWeight (2*k) (Nat.sqrt n) := by
    unfold stageWeight
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have h : n+1 ≤ (Nat.sqrt n+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
    exact_mod_cast h
  exact (mul_le_mul hs (Letter.Center.Test.lp_le hp _) (moment_nonneg ..) (weight_nonneg ..)).trans
    (crop_bound x (Nat.sqrt n) (2*k) 0 hp)

theorem patch_close (v : Model Q Δ m A) (x : regular v.fixed) :
    Close (ball v.fixed v.homogeneous x) (patch v x) := by
  refine (adjusted_close v.fixed v.homogeneous x).trans ?_
  refine small_of_bounds fun p hp k =>
    ⟨8 * size v.fixed (2*(k+3)+0) p x.val,.of_forall fun n => ?_⟩
  let z := x - crop v.fixed (Nat.sqrt n) x
  have he : region v.fixed v.homogeneous x n - patch v x n =
      region v.fixed v.homogeneous z n := by
    simp only [z,patch,region,map_sub,sum_sub_distrib]
  have hc : ((box n).card:ℝ) ≤ 8 * stageWeight 3 n := by
    refine card_bound 0 n ?_
    intro i hi
    simpa only [zero_add] using (mem_move (Λ := box n) 0 i).mpr hi
  have hm : moment p (region v.fixed v.homogeneous z n) ≤
      8 * stageWeight 3 n * moment p z := by
    unfold moment region
    rw [Submodule.coe_sum]
    refine (finite_lp (box n) (fun u => (shiftMap v.fixed v.homogeneous u z).val)
      (by omega : 1 ≤ p) (fun _ _ => regular_moment _ p)).trans ?_
    simp only [shiftMap_apply,translate_norm,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc lpNorm_nonneg
  rw [Pi.sub_apply,he]
  refine (mul_le_mul_of_nonneg_left hm (weight_nonneg ..)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cropped v x n (k+3) hp) (by norm_num : (0:ℝ) ≤ 8))
  rw [weight_mul k]
  unfold z
  exact le_of_eq (by ring)

theorem tame_patch (v : Model Q Δ m A) (x : regular v.fixed) : Tame v (patch v x) :=
  Tame.local_bound ((patch_close v x).symm.moderate
    (Meet.Restart.Layer.adjusted_moderate v.fixed v.homogeneous x)) (patch_supported v x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
