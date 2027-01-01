module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.End

/-! Each contact tail has only one additional item besides its finite template. Its initial scales have a uniform lower bound in coordinates of the last shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

def fraction (F : Frame κ) (T : Tuning κ) :=
  min 1 (min (F.finer T.soft).val (F.ends.unit.val/F.ratio.val))

theorem fraction_pos (F : Frame κ) (T : Tuning κ) : 0 < fraction F T :=
  lt_min one_pos (lt_min (F.finer T.soft).property
    (div_pos F.ends.unit.property F.ratio.property))

theorem end_cluster (hf : Fit F) (T : Tuning κ) (b : End F) (q : Flow.Sphere) (n : ℕ) :
    Cluster F.ratio.val (1 + capSize F) 4 (fraction F T)
      (bottom F.ratio q n) (endWord F T b q n) := by
  have hr := (bottom F.ratio q n).2.property.le
  have he : fraction F T ≤ 4 := (min_le_left ..).trans (by norm_num : (1:ℝ) ≤ 4)
  cases b with
  | inl c =>
    have ht := leaf_cluster F T (bottom F.ratio q n) c
    have hl := mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 4) hr
    refine ⟨by norm_num,fraction_pos F T,he,ht.count,ht.size.trans (Nat.le_add_right ..),
      fun i => (ht.center i).trans hl,fun i => ?_,fun i => (ht.last i).trans hl⟩
    exact (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_left ..)) hr).trans
      (ht.first i)
  | inr i =>
    have ht := (fits_inner hf i).lower hf (inner_size F i) q n
    refine ⟨by norm_num,fraction_pos F T,he,ht.count,ht.size.trans (Nat.le_add_left ..),
      ht.center,fun i => ?_,ht.last⟩
    exact (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right ..)) hr).trans
      (ht.first i)

theorem segment_count (hf : Fit F) (T : Tuning κ) (b : End F) (q : Flow.Sphere) (n : ℕ) :
    count (segment F T b q n).2 = n := by
  rw [segment,count_join,count_ring,(end_cluster hf T b q n).count,add_zero]

theorem segment_card (hf : Fit F) (T : Tuning κ) (b : End F) (q : Flow.Sphere) (n : ℕ) :
    (segment F T b q n).1 ≤ 1 + (1 + capSize F) :=
  Nat.add_le_add (card_ring _ n) (end_cluster hf T b q n).size

theorem segment_bounds (hf : Fit F) (T : Tuning κ) (b : End F) (q : Flow.Sphere)
    (n : ℕ) (i : Fin (segment F T b q n).1) :
    radius (((segment F T b q n).2 i).center-q.1) ≤ 4 * (bottom F.ratio q n).2.val ∧
      fraction F T * (bottom F.ratio q n).2.val ≤ ((segment F T b q n).2 i).first := by
  unfold segment at *
  cases i using Fin.addCases with
  | left i =>
    simp only [Flow.join,Fin.append_left]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have hr := (bottom F.ratio q (n+1)).2.property.le
      exact ⟨(radial_zero q.1).trans_le (mul_nonneg (by norm_num) hr),
        mul_le_of_le_one_left hr (min_le_left ..)⟩
  | right i =>
    simp only [Flow.join,Fin.append_right]
    exact ⟨(end_cluster hf T b q n).center i,(end_cluster hf T b q n).first i⟩

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
