module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Reference
import Mathlib.Tactic.Linarith

/-! Choose a measurable minimizer over a finite menu. Its value is continuous even where the chosen vector jumps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Normalize (Slot)
open Response.Block (Ready signal)
open scoped Classical Topology

namespace Signal

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {n m : ℕ} {t D z b b₀ b₁ H : ℝ} {μ : FieldLaw 2}
    {ψ : RealTest} {f : I → RealTest} {g : J → RealTest} {U : Reader (A × Tag.Bits)}


open Metric

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {F : E → E → ℝ} {r : ℝ}

theorem finite_min (hc : ∀ y, Continuous fun x => F x y) (s : Finset E) :
    ∃ M : E → E, Measurable M ∧ Continuous (fun x => F x (M x)) ∧
      ∀ x, ∀ y ∈ s, F x (M x) ≤ F x y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,measurable_const,hc _,fun _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert y s _ ih =>
    obtain ⟨M,hm,ht,hb⟩ := ih
    let N := fun x => if F x y ≤ F x (M x) then y else M x
    have he (x) : F x (N x) = min (F x y) (F x (M x)) := by
      unfold N
      split
      · exact (min_eq_left ‹_›).symm
      · exact (min_eq_right (le_of_not_ge ‹_›)).symm
    refine ⟨N,Measurable.ite (measurableSet_le (hc _).measurable ht.measurable)
      measurable_const hm,?_,?_⟩
    · simp_rw [he]
      exact (hc y).min ht
    intro x z hz
    rw [he]
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact min_le_left _ _
    exact (min_le_right _ _).trans (hb _ _ hz)

theorem menu [ProperSpace E] (hc : ∀ y, Continuous fun x => F x y)
    (hp : ∀ x y, 0 ≤ F x y) (hr : 0 < r)
    (hs : ∀ x z, dist x z ≤ r → ∀ y, F x y ≤ 2*F z y + 1/32) (H : ℝ) :
    ∃ M : E → E, Measurable M ∧ Continuous (fun x => F x (M x)) ∧
      ∀ x, ‖x‖ ≤ H → ∀ y, F x (M x) ≤ 4*F x y + 5/32 := by
  have ha (x : E) : ∃ z, ∀ y, F x z ≤ F x y + 1/32 := by
    have h₀ : BddBelow (Set.range (F x)) := ⟨0,by rintro _ ⟨y,rfl⟩; exact hp _ _⟩
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (F x))
      (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 1/32))
    exact ⟨z,fun y => hz.le.trans (add_le_add_left
      (csInf_le h₀ (Set.mem_range_self y)) _)⟩
  choose Z hZ using ha
  obtain ⟨_,_,hf,hd⟩ := (isCompact_closedBall (0:E) H).finite_cover_balls hr
  obtain ⟨M,hm,ht,hb⟩ := finite_min hc (hf.toFinset.image Z)
  refine ⟨M,hm,ht,fun x hx y => ?_⟩
  obtain ⟨z,hz,hh⟩ := Set.mem_iUnion₂.mp (hd (mem_closedBall.mpr ((dist_zero_right x).trans_le hx)))
  have h := (mem_ball.mp hh).le
  refine (hb x (Z z) (Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hz))).trans ?_
  linarith only [hs x z h (Z z),hZ z y,hs z x ((dist_comm _ _).trans_le h) y]

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
