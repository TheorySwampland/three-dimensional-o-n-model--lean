module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Boundaries
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Trim

/-! A clipped region agrees with the original away from the two
contacts. In the small windows it is bounded by the intersection
and union with the reference disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Set Metric
open Edge (trim)
open Bow.Fan (reach)

variable {p q t : ℂ} {a b w : ℝ} {X Y R S U V : Set ℂ}

theorem edge_inter (U V : Set ℂ) : frontier (U ∩ V) ⊆ frontier U ∪ frontier V :=
  (frontier_inter_subset U V).trans (union_subset_union inter_subset_left inter_subset_right)

theorem edge_union (U V : Set ℂ) : frontier (U ∪ V) ⊆ frontier U ∪ frontier V :=
  (frontier_union_subset U V).trans (union_subset_union inter_subset_left inter_subset_right)

structure Hybrid (X Y R S : Set ℂ) (p q : ℂ) (a b : ℝ) (V : Set ℂ) : Prop where
  opened : IsOpen V
  boundary : frontier V ⊆ trace X Y R p q a b
  includes : S ∩ R ⊆ V
  inside : V ⊆ S ∪ R
  fixed : ∀ x, a < reach p q x → (x ∈ V ↔ x ∈ S)

theorem Hybrid.inter (hu : Hybrid X Y R S p q a b U) (hv : Hybrid X Y R S p q a b V) :
    Hybrid X Y R S p q a b (U ∩ V) where
  opened := hu.opened.inter hv.opened
  boundary := (edge_inter U V).trans (union_subset hu.boundary hv.boundary)
  includes := subset_inter hu.includes hv.includes
  inside := inter_subset_left.trans hu.inside
  fixed x he := by rw [mem_inter_iff,hu.fixed x he,hv.fixed x he,and_self]

theorem trim_fixed (h : b ≤ a) {x : ℂ} (hd : a < dist x t) :
    x ∈ trim R t a b U ↔ x ∈ U := by
  constructor
  · rintro ((⟨hx,_⟩|⟨hx,_⟩)|⟨_,hx⟩)
    · exact hx
    · exact hx
    exact (hd.not_ge ((mem_ball.mp hx).le.trans h)).elim
  exact fun hx => .inl (.inr ⟨hx,fun he => hd.not_ge (mem_closedBall.mp he)⟩)

theorem Hybrid.trimmed (hu : Hybrid X Y R S p q a b U) (hr : IsOpen R)
    (ht : t = p ∨ t = q) (hb : 0 < b) (ha : b ≤ a) :
    Hybrid X Y R S p q a b (trim R t a b U) := by
  refine ⟨Edge.trim_open hr hu.opened,?_,fun x hx => .inl (.inl ⟨hu.includes hx,hx.2⟩),?_,?_⟩
  · have hR : frontier R ⊆ trace X Y R p q a b := fun _ h => .inl (.inr h)
    have hc (s : ℝ) (hs : s = a ∨ s = b) :
        frontier (ball t s) ⊆ trace X Y R p q a b :=
      fun _ h => .inr (mem_iUnion₂.mpr ⟨(t,s),member.mpr ⟨ht,hs⟩,frontier_ball_subset_sphere h⟩)
    unfold trim
    refine (edge_union ..).trans (union_subset
      ((edge_union ..).trans (union_subset
        ((edge_inter ..).trans (union_subset hu.boundary hR)) ?_))
      ((edge_inter ..).trans (union_subset hR (hc _ (.inr rfl)))))
    rw [sdiff_eq]
    refine (edge_inter ..).trans (union_subset hu.boundary ?_)
    rw [frontier_compl,← closure_ball t (hb.trans_le ha).ne']
    exact frontier_closure_subset.trans (hc _ (.inl rfl))
  · rintro x ((he|he)|he)
    · exact hu.inside he.1
    · exact hu.inside he.1
    exact .inr he.1
  intro x hx
  have he : a < dist x t := ht.elim (fun e => e.symm ▸ (lt_min_iff.mp hx).1)
    (fun e => e.symm ▸ (lt_min_iff.mp hx).2)
  exact (trim_fixed ha he).trans (hu.fixed x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
