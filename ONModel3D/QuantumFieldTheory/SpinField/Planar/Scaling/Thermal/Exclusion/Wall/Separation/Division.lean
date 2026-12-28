module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Fork

/-! A hole in the common plane of two closed sides. The control
ring is retained on the plane, while any observed off-plane spins
belong to the old configuration. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

structure Division (A B E G J : Set Site) : Prop where
  cover : ∀ x, x ∈ A ∨ x ∈ B
  plane : A ∩ B ⊆ E
  kept : E ⊆ G ∪ (A ∩ B)
  ring : J ⊆ (A ∩ B) ∩ G

def band (A B G : Set Site) := (A ∩ B) ∩ G

variable {A B E G J : Set Site} {X : Reading}

namespace Division

theorem swap (h : Division A B E G J) : Division B A E G J := by
  refine ⟨fun x => (h.cover x).symm,?_,?_,?_⟩ <;>
    rw [Set.inter_comm B A]
  · exact h.plane
  · exact h.kept
  exact h.ring

theorem band_le (h : Division A B E G J) : band A B G ⊆ E :=
  Set.inter_subset_left.trans h.plane

theorem commute (h : Division A B E G J) (hx : Valid X) (hd : DependsOn X E) :
    average G J (average A (band A B G) X) =
      average A (band A B G) (average G J X) := by
  refine funext fun σ => average_commute hx hd ?_ Set.inter_subset_right
    (h.ring.trans (Set.inter_subset_left.trans Set.inter_subset_left)) σ
  intro x he
  exact (h.kept he).elim Or.inr fun hv => .inl hv.1

theorem commute_both (h : Division A B E G J) (hx : Valid X) (hd : DependsOn X E) :
    average G J (fork A B (band A B G) X) =
      fork A B (band A B G) (average G J X) := by
  have he : DependsOn (average B (band A B G) X) E :=
    (average_scope _ _ hd).mono (Set.union_subset Set.inter_subset_left h.band_le)
  have hu := h.swap.commute hx hd
  rw [show band B A G = band A B G by rw [band,band,Set.inter_comm B A]] at hu
  rw [fork,fork,h.commute (average_valid _ _ hx) he,hu]

theorem one_side (h : Division A B E G J) (hx : Valid X) (hd : DependsOn X (E ∩ A)) :
    (∫ σ, fork A B (band A B G) X σ ∂replaced G J) = ∫ σ, X σ ∂replaced G J := by
  have hu := h.swap.commute hx (hd.mono Set.inter_subset_left)
  rw [show band B A G = band A B G by rw [band,band,Set.inter_comm B A]] at hu
  have hs := (average_scope G J hd)
  have ht : (((E ∩ A) ∩ G) ∪ J) ∩ B ⊆ band A B G := by
    rintro _ ⟨⟨⟨_,ha⟩,hg⟩|hj,hb⟩
    · exact ⟨⟨ha,hb⟩,hg⟩
    exact h.ring hj
  rw [fork_swap (K := band A B G) h.cover Set.inter_subset_left hx,fork,
    average_fixed _ (hd.mono Set.inter_subset_right)]
  change (∫ σ, average B (band A B G) X σ ∂resample vacuum G J) =
    ∫ σ, X σ ∂resample vacuum G J
  rw [integral_resample _ _ _ (average_valid _ _ hx),hu,integral_resample _ _ _ hx]
  exact (integral_resample vacuum B (band A B G) (average_valid G J hx)).symm.trans
    (redrawn ht (average_valid _ _ hx) hs)

end Division
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
