module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Piece
import Mathlib.Tactic.Linarith

/-! The three gaps have a common base width and a common
number of dyadic levels. Their lattice estimates can be used
simultaneously for one operator on the exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut.Chart

open Set Metric

variable {N A B : Set ℂ} {c x y : ℂ} {d b s t : ℝ} {k l : ℕ} (g : Chart N c d b k)

theorem sides_gap (ha : A ⊆ closedBall c (d/4)) (hx : x ∈ A ∪ g.left s t)
    (hy : y ∈ g.right s t) : 22*g.r t x ≤ dist x y := by
  have hh : g.cross.radius ≤ dist y c := hy.2
  have ht := dist_triangle y x c
  rw [dist_comm y x] at ht
  rcases hx with hx|hx
  · linarith only [g.cross.mid.1,g.narrow t x,hh,ht,mem_closedBall.mp (ha hx),g.size]
  have he : 22*g.r t x < |dist x c - g.cross.radius| := lt_of_not_ge hx.1.2
  rw [abs_of_neg (sub_neg.mpr (show dist x c < g.cross.radius from hx.2))] at he
  linarith only [hh,ht,he]

theorem ends_gap (ht : 0 < t) (ha : A ⊆ closedBall c (d/4))
    (hx : x ∈ g.ends s t) (hy : y ∈ A ∪ g.unread s t) : 22*g.r t x ≤ dist x y := by
  rcases hy with hy|hy
  · have hh := (abs_le.mp (show |dist x c - g.cross.radius| ≤ 22*g.r t x from hx.1.2)).1
    linarith only [g.size,g.cross.mid.1,hh,g.narrow t x,mem_closedBall.mp (ha hy),dist_triangle x y c]
  have hh := mul_lt_mul_of_pos_left (g.span_head (t := t) hx.2) g.pos
  have hn : 22*g.r t x < 2*t := by
    unfold r
    linarith only [hh,mul_le_mul_of_nonneg_right g.slope_le ht.le,ht]
  obtain ⟨p,hp,he⟩ := hx.2
  by_contra! h
  apply hy.2
  have hd := dist_triangle y x p
  rw [dist_comm y x] at hd
  exact ⟨p,hp,by linarith only [hn,h,hd,he]⟩

theorem carries (ha : A ⊆ closedBall c (d/4)) (he : Disjoint N A) (hb : ball c (2*d) ⊆ B)
    (ht : 0 < t) (hd : 100*t ≤ d) (hl : 22*d < 2^l*t) (hs : 0 < s) (hu : s ≤ b*t) :
    Lift.Carries (512*number k b) l A (bed N c d s) (g.sample s t) B := by
  have hd' : t ≤ d := by linarith only [ht,hd]
  have hsub : bed N c d s ⊆ closedBall c d :=
    (bed_subset g.opened hs.le).trans (inter_subset_right.trans ball_subset_closedBall)
  have hp : A ∪ g.left s t ⊆ closedBall c d :=
    union_subset (ha.trans (closedBall_subset_closedBall (by linarith only [g.size])))
      (g.left_bed.trans hsub)
  have h₁ : g.ends s t ⊆ closedBall c d := fun _ hx => hsub (g.in_bed hx.1)
  have h₂ : g.rest s t ⊆ closedBall c d := fun _ hx => hsub (g.in_bed hx.1)
  refine (g.layout hs.le hd ha he hb).carries
    (g.strip ht hd' hl hb hp (fun _ hx _ hy => g.sides_gap ha hx hy))
    (g.strip ht hd' hl hb h₁ (fun _ hx _ hy => g.ends_gap ht ha hx hy))
    (g.strip ht hd' hl hb h₂ ?_)
  intro x hx y hy
  change y ∉ g.record s t ∪ g.sample s t at hy
  rw [g.complete] at hy
  exact g.mid_gap ht hd' hs hu (g.in_bed hx.1) hx.1.2 hx.2 (fun h => hy (.inl h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut.Chart
