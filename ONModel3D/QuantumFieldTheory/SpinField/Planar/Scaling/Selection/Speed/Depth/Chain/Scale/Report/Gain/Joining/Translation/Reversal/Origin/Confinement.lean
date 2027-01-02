module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Activity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Grade

/-! The marked word never leaves its ambient set of sites. A grade greater than the current truncation excludes any such support without changing the insertion operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)

variable {n : ℕ}

def outsideGrade (n : ℕ) (w : Mark F u r X) : ℕ :=
  if w.1 ⊆ X then 0 else n+1

theorem track_inside (w : Mark F u r X) (z : Site × Fiber F u r X) :
    (Bare.track w.1 z).1 ⊆ X ↔ w.1 ⊆ X := by
  rw [Bare.track]
  by_cases h : z.1 ∈ X
  · rw [ite_eq_left h]
    exact insert_subset_iff.trans (and_iff_right h)
  rw [ite_eq_right h]

def guarded (n : ℕ) : Record F (Mark F u r X) η θ B X :=
  { marked D with
    used := outsideGrade n
    support := by
      intro a i w f hf
      change N.eval _ (D.visit a i w) f = 0
      rw [Bare.visit,N.eval_reindex]
      have he : N.pre (Bare.track w.1) (Bare.measurable_track w.1) f = 0 := by
        refine Table.ext fun z => ?_
        rw [N.pre_apply]
        refine hf _ ?_
        simp only [outsideGrade,track_inside w z]
        exact Nat.le_succ _
      rw [he,map_zero] }

omit [Fintype A] in
theorem source_inside (n i : ℕ) :
    labelledSource S v J U W t c i ∈ grade (outsideGrade n) (0+i) := by
  rw [labelledSource,Seed.polynomial,_root_.sum_apply]
  refine (grade _ _).sum_mem fun y _ => ?_
  intro f hf
  change N.eval _ (Seed.stamp F u r X y.val
    (Seed.assigned (Seed.augment S) (Seed.augmented J U W t) W
      (mem_powersetCard.mp y.property).1 (mem_powersetCard.mp y.property).2 c
      (fun _ => (1,t⁻¹ • v)))) f = _
  rw [Seed.stamp,N.eval_reindex]
  have he : N.pre (fun w : Fiber F u r X => (y.val,w))
      (measurable_const.prodMk measurable_id) f = 0 := by
    refine Table.ext fun w => ?_
    rw [N.pre_apply]
    exact hf _ (by rw [outsideGrade,ite_eq_left (mem_powersetCard.mp y.property).1]; exact Nat.zero_le _)
  rw [he,map_zero]

omit [Fintype A] in
theorem reverse_inside (n : ℕ) :
    (marked D).reverse (labelledSource S v J U W t c) n ∈ grade (outsideGrade n) n := by
  have h := (marked D).reverse_grade (labelledSource S v J U W t c)
    ((guarded D n).operation_local n) (source_inside S v J U W t c n)
  rw [Nat.zero_add] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
