module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Bound
import Mathlib.Tactic.Ring

/-! Pass the exceptional-event estimate to private processing on each
side of a separated pair of records. No marginal of the conditioning
data needs to be bounded below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

open MeasureTheory Finset White
variable {ν : Channel.State} {X H : ℝ} {A B L R : Finset Label}
    {a b ab l r lr lb : Sample → ℝ}

def shared (a b ab : Sample → ℝ) (p : Sample) := ab p - a p - b p

private theorem common (hd : Disjoint A B) (hl : L ⊆ A) : A ∩ (L ∪ B) = L := by
  ext x
  simp only [mem_inter, mem_union]
  exact ⟨fun h => h.2.resolve_right (disjoint_left.mp hd h.1),fun h => ⟨hl h, Or.inl h⟩⟩

theorem trim (ha : Reading ν X A a) (hb : Reading ν X B b)
    (hab : Reading ν X (A ∪ B) ab) (hl : Reading ν X L l) (hr : Reading ν X R r)
    (hlr : Reading ν X (L ∪ R) lr) (hlb : Reading ν X (L ∪ B) lb)
    (hd : Disjoint A B) (hL : L ⊆ A) (hR : R ⊆ B)
    (h : Estimate ν X (shared a b ab) H) : Estimate ν X (shared l r lr) (H + 4) := by
  have hh := ha.bound hlb hl hab (common hd hL)
    (union_subset subset_union_left (union_subset_union hL (Subset.refl _)))
  have he : B ∩ (L ∪ R) = R := by
    rw [union_comm L R]
    exact common (Disjoint.mono_right hL hd.symm) hR
  have hk := hb.bound hlr hr hlb he
    (union_subset subset_union_right (union_subset_union (Subset.refl _) hR))
  have ht := (h.add hh).add hk
  rw [show H + 2 + 2 = H + 4 by ring] at ht
  apply ht.dominate (f := shared l r lr) ((hlr.finite.sub hl.finite).sub hr.finite)
  intro p
  exact le_of_eq (by dsimp only [shared, loss]; ring)

/-- The central observations need only be paid once, under the joint
spin pins. Both conditioning marginals enter through normalized ratios. -/
theorem condition {I J P Q Z : Finset Label} {i j u v z : Sample → ℝ} {F : ℝ}
    (hl : Reading ν X L l) (hr : Reading ν X R r)
    (hi : Reading ν X I i) (hj : Reading ν X J j)
    (hp : Reading ν X P u) (hq : Reading ν X Q v)
    (hz : Reading ν X Z z)
    (he : L ∩ J = I) (ha : L ∪ J ⊆ P)
    (hd : Disjoint I R) (hb : I ∪ R ⊆ Q)
    (h : Estimate ν X (shared l r lr) H)
    (hm : Estimate ν X (fun p => z p - lr p) F) :
    Estimate ν X (loss z j u v) (H + 4 + F) := by
  have h₁ := hl.bound hj hi hp he ha
  have h₂ := hi.bound hr (Reading.zero ν X) hq (disjoint_iff_inter_eq_empty.mp hd) hb
  have ht := ((h.add h₁).add h₂).add hm
  rw [show H + 2 + 2 = H + 4 by ring] at ht
  apply ht.dominate (f := loss z j u v) (((hz.finite.add hj.finite).sub hp.finite).sub hq.finite)
  intro p
  exact le_of_eq (by dsimp only [shared, loss]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
end
