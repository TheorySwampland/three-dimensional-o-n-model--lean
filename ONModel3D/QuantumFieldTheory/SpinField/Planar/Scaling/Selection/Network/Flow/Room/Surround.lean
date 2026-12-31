module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Orientation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Descendants, ancestors and template legs after cutting a marked chain. These identities hold for both endpoints, including the first and last mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Metric MeasureTheory
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {q s : Sphere} {w : Family} {i j : Item}
    {k : ℕ} {S : Finset Space} {z : Space}
variable {v : Family} {m n : ℕ} {t : Spacing} {x y : Point 2}

theorem MarkAt.inside_low (hm : MarkAt B s k i) (A : ℝ) (hj : Within A B j i) :
    Within A B j (lowItem B s i) := by
  obtain ⟨t,n,rfl,hk,hs⟩ := hm
  rw [Within] at hj ⊢
  simpa only [lowItem,Sum.map_inr,ite_true,Item.hole,Item.center,Sum.elim_inr] using! hj

theorem MarkAt.high_surrounded (hm : MarkAt B s k i) (h : Ratio A B) (hj : Within A B i j)
    (hb : (s,i) ∈ highSet B) : Within A B (highItem B h.base s i) j :=
  (hm.high h hb).1.within (Fragment.refl _ _ _) h.pos.le hj

theorem MarkAt.low_surrounded (hm : MarkAt B s k i) (h : Ratio A B) (hj : Within A B i j)
    (hb : (s,i) ∈ lowSet) : Within A B (lowItem B s i) j :=
  (hm.low h hb).1.within (Fragment.refl _ _ _) h.pos.le hj

theorem MarkAt.high_encloses (hm : MarkAt B s k i) (h : Ratio A B)
    (hb : (s,i) ∈ highSet B) : Encloses A s (highItem B h.base s i) := by
  have hu := hm.high h hb
  rw [Encloses,hu.1.same,(hm.bounds h).1,radial_zero,zero_add]
  exact hu.2.2

theorem MarkAt.chain (hm : MarkAt B s k i) : 0 < i.marks := by
  obtain ⟨t,n,rfl,_,_⟩ := hm
  exact Nat.succ_pos _

theorem MarkAt.edge_le (hm : MarkAt B s k i) (h : Ratio A B) :
    i.hole A ≤ edge A B k s.2.val := by
  by_cases hk : k = 0
  · rw [edge,ite_eq_left hk]
    exact (hm.bounds h).2.2.2
  have h₁ : (s,i) ∈ lowSet := by
    obtain ⟨t,n,rfl,_,hs⟩ := hm
    exact (low_mem_iff h hs).mpr (Nat.pos_of_ne_zero hk)
  have hu := hm.low h h₁
  exact (hu.1.hole.trans (hole_bound h _)).trans_eq hu.2.2

theorem MarkAt.before_not_inside (hm : MarkAt B s k i) (h : Ratio A B)
    (ho : Outside A B s j) (hb : (s,i) ∈ lowSet) :
    ¬Within A B j (lowItem B s i) := by
  intro hu
  have hk := hm.low h hb
  have hw := hk.2.1
  unfold Inside at hw
  have hc := hk.1.same.trans (hm.bounds h).1
  rw [Within,hc] at hu
  have hh := hole_bound h (lowItem B s i)
  have hi : Inside A B s j := by
    unfold Inside
    linarith only [hw,hu,hh,radial_pos (lowItem B s i).center s.1]
  exact hi.excludes h ho

theorem Small.within_iff (hi : Small A B s i) (ho : Outside A B s j) (h : Ratio A B) :
    Within A B i j ↔ Encloses A s j := by
  refine ⟨fun hw => ?_,hi.within⟩
  rcases ho with ha|ha
  · exact False.elim (apart_excludes h (hi.apart ha) hw)
  exact ha

theorem MarkAt.high_within_iff (hm : MarkAt B s k i) (h : Ratio A B)
    (hb : (s,i) ∈ highSet B) : Within A B (highItem B h.base s i) j ↔ Within A B i j := by
  obtain ⟨t,n,rfl,hk,hs⟩ := hm
  have hu := (high_mem_iff h hs).mp hb
  have he : (highItem B h.base s (.inr (s.1,t,n))).last B = t.val*B^n := by
    simp only [highItem,Sum.map_inr,ite_true,(cuts h hk hs).2]
    change t.val*B^(k+1)*B^(n-(k+1)) = t.val*B^n
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hu]
  rw [Within,he]
  simp only [highItem,Sum.map_inr,ite_true]
  rfl

theorem MarkAt.outside_high (hm : MarkAt B s k i) (h : Ratio A B)
    (hb : (s,i) ∈ highSet B) (hj : Free A B j i) (ho : Outside A B s j) :
    ¬Within A B j (highItem B h.base s i) := by
  rcases hj with ha|ha|ha
  · have hg := (hm.high h hb).1
    apply apart_excludes h
    rw [Apart,hg.same]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg.last h.pos.le)).trans_lt ha
  · exact False.elim (((hm.outside_iff h (Or.inr (Or.inl ha))).mpr ho) ha)
  exact within_excludes h (hm.high_surrounded h ha hb)

theorem Small.outside_not_within (hi : Small A B s i) (ho : Outside A B s j) (h : Ratio A B) :
    ¬Within A B j i := by
  rcases ho with ha|ha
  · have ha' := hi.apart ha
    rw [Apart,add_comm,radius_flip] at ha'
    exact apart_excludes h ha'
  exact within_excludes h (hi.within ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
