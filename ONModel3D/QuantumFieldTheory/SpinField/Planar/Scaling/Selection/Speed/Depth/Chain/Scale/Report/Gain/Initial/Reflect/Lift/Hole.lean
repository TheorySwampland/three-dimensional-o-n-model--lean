module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive projection with a fixed charge and disjoint angular cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Lift

open MeasureTheory Finset Reference Carrier Readout
open Critical Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word Sensor)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {M l ℓ ℓ' r s t : ℕ} {x z : Site}

theorem combine_le (M : ℕ) (hr : r < s) : combine r M ≤ width M*s := by
  have h := Nat.mul_le_mul_left (width M) hr
  rw [Nat.mul_succ] at h
  unfold combine
  rw [Nat.mul_comm r]
  exact (Nat.add_le_add_left (by unfold width; omega : M ≤ width M) _).trans h

theorem le_combine (M t : ℕ) : width M*t ≤ combine t M := by
  rw [Nat.mul_comm]
  exact Nat.le_add_right _ _

/-- The distant coarse end does not read any daughter in the hole. -/
theorem separated_region (hr : r < s)
    (hd : 4*((t:ℝ)+(width M:ℝ)*s) < dist z (width M • x)) :
    Disjoint (region M (moveBox x (box r))) (moveBox z (box t)) := by
  rw [region_move]
  refine (separate (x := z) (y := width M • x) ?_).symm
  have h : (combine r M:ℝ) ≤ (width M:ℝ)*s := by exact_mod_cast combine_le M hr
  linarith only [h,hd,Nat.cast_nonneg (α := ℝ) t,Nat.cast_nonneg (α := ℝ) (combine r M)]

/-- The corresponding angular reference cubes also remain disjoint. -/
theorem separated_cube (hw : width ℓ' = width ℓ*width M)
    (hd : 4*((t:ℝ)+(width M:ℝ)*s) < dist z (width M • x)) :
    Disjoint (Wall.cube (width ℓ • z) (width ℓ*t))
      (Wall.cube (width ℓ' • x) (width ℓ'*s)) := by
  rw [hw,mul_smul]
  apply separate
  rw [contactTile_dist (width_pos ℓ),← dist_eq_norm]
  push_cast
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hd (Nat.cast_pos.mpr (width_pos ℓ)))
  ring

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {f g : (Site → A) → ℝ} {κ : ℝ} (T : Site → Word A M → Law A)

/-- On the projection radius both the uniform charge and the
pointwise upper bound by a distant end hold simultaneously. -/
theorem hole (hf : Reads (box (4*l)) f)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hT : ∀ i y a, κ ≤ (T i y).mass a)
    (hg : Reads (moveBox x (box r)) g) (hr : r < s) (hfg : ∀ w, f w ≤ g w)
    (hd : 4*((reach M l z:ℝ)+(width M:ℝ)*s) < dist z (width M • x)) :
    let O := moveBox z (box (reach M l z))
    ∃ G, Reads (region M (box (4*l)) \ O) G ∧
      (∀ w, along T f w ≤ G w) ∧ (∀ w, G w ≤ along T g w) ∧
      ∀ p : Letters A, Readout.expect p G ≤ (κ⁻¹)^27 * Readout.expect p (along T f) := by
  intro O
  refine ⟨projected O (along T f),projection (reads T hf) O,le_projected (reads T hf) O,
    projected_le (reads T hg) (along_mono T hf hg hfg) (separated_region hr hd),fun p => ?_⟩
  have h := projected_mean T hf hk hk' hT (affected (reach_clear M l z)) p
  rw [nearby_card] at h
  exact h

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
