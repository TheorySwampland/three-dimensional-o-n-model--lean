module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Geometry around the leading mark. One fixed ball may be used for
all the small frames, the observation functional and the other marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

variable {n : ℕ} {R₀ R d : ℝ} {x a b : Point 2} {z : Config 2 n}

/-- All possible positions of one mark in a closed ball are separated
from the other marks and the wall input. -/
structure Clearing (R₀ : ℝ) (x : Point 2) (z : Config 2 n) (R : ℝ) : Prop where
  pos : 0 < R
  other : Free₀ R₀ z
  far : ∀ a ∈ closedBall x R, 10*(R₀+R) < ‖a‖
  away : ∀ a ∈ closedBall x R, ∀ i, 10*(R+R) < dist a (z i)
  separate : ∀ i j, i ≠ j → 10*(R+R) < dist (z i) (z j)
  outer : ∀ i, 10*(R₀+R) < ‖z i‖

theorem clearing (hx : Free₀ R₀ (Fin.cons x z)) : ∃ R, Clearing R₀ x z R := by
  obtain ⟨r,hr,hs,hf⟩ := exists_apart hx.1 hx.2
  have h₁ (k : Fin n) : 10*(r+r) < dist x (z k) := hs 0 k.succ (Fin.succ_ne_zero k).symm
  have h₂ : 10*(R₀+r) < ‖x‖ := hf 0
  have h₃ (k : Fin n) : 10*(R₀+r) < ‖z k‖ := hf k.succ
  have h₄ (i j : Fin n) (h : i ≠ j) : 10*(r+r) < dist (z i) (z j) :=
    hs i.succ j.succ fun h' => h (Fin.succ_injective _ h')
  refine ⟨r/2,half_pos hr,⟨(Fin.cons_injective_iff.mp hx.1).2,fun k => hx.2 k.succ⟩,
    fun a ha => ?_,fun a ha k => ?_,fun i j hij => ?_,fun i => ?_⟩
  · have hu' := norm_sub_norm_le x a
    rw [← dist_eq_norm,dist_comm] at hu'
    linarith only [h₂,hu',mem_closedBall.mp ha,hr]
  · have ht := dist_triangle_left x (z k) a
    linarith only [h₁ k,mem_closedBall.mp ha,ht,hr]
  · linarith only [h₄ i j hij,hr]
  · linarith only [h₃ i,hr]

theorem Clearing.no_mark (h : Clearing R₀ x z R) (ha : a ∈ closedBall x R) (i : Fin n) : z i ≠ a := by
  intro he
  have h₁ := h.away a ha i
  rw [he,dist_self] at h₁
  linarith only [h₁,h.pos]

theorem Clearing.free (h : Clearing R₀ x z R) (ha : a ∈ closedBall x R) : Free₀ R₀ (Fin.cons a z) := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨?_,h.other.1⟩,?_⟩
  · rintro ⟨i,hi⟩
    exact h.no_mark ha i hi
  · intro i
    cases i using Fin.cases with
    | zero =>
      change 10*R₀ < ‖a‖
      linarith only [h.far _ ha,h.pos]
    | succ i => exact h.other.2 i

theorem Clearing.free_pair (h : Clearing R₀ x z R) (ha : a ∈ closedBall x R) (hb : b ∈ closedBall x R)
    (hne : a ≠ b) : Free₀ R₀ (Fin.cons a (Fin.cons b z)) := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨?_,(h.free hb).1⟩,?_⟩
  · rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact hne hi.symm
    | succ i => exact h.no_mark ha i hi
  · intro i
    cases i using Fin.cases with
    | zero => exact (h.free ha).2 0
    | succ i => exact (h.free hb).2 i

/-- The position in physical coordinates of a point in the unit frame. -/
def frameMap (x : Point 2) (d : ℝ) (y : Point 2) : Point 2 := x + d • (y-base)

theorem frameMap_add (x : Point 2) (d : ℝ) (y : Point 2) : frameMap x d y = d • y + (x - d • base) := by
  rw [frameMap,smul_sub]
  abel

theorem seat_close (x : Point 2) (hd : 0 < d) (hd' : 2*d < R) : x - d • base ∈ closedBall x R := by
  rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg hd.le,base_norm]
  have hu : unit/256 ≤ 1 := by unfold unit; norm_num
  exact (mul_le_of_le_one_right hd.le hu).trans (by linarith only [hd,hd'])

theorem frameMap_close (x : Point 2) (hd : 0 < d) (hd' : 2*d < R) (ha : dist a base ≤ unit/512) :
    frameMap x d a ∈ closedBall x R := by
  rw [mem_closedBall,frameMap,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le,← dist_eq_norm]
  have hu : unit/512 ≤ 1 := by unfold unit; norm_num
  exact (mul_le_of_le_one_right hd.le (ha.trans hu)).trans (by linarith only [hd,hd'])

theorem frameMap_injective (x : Point 2) (hd : 0 < d) : Function.Injective (frameMap x d) :=
  fun _ _ h => sub_left_injective (smul_right_injective _ hd.ne' (add_left_cancel h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
