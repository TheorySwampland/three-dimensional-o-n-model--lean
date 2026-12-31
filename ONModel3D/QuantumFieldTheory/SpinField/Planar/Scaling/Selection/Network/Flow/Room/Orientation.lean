module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Splice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The inner side consists of descendants of the active chain. An enclosing item contains either fragment and all protected templates at the seam. -/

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

def Encloses (A : ℝ) (s : Sphere) (j : Item) : Prop :=
  radius (j.center-s.1)+A*s.2.val < j.hole A

def Small (A B : ℝ) (s : Sphere) (i : Item) : Prop :=
  radius (i.center-s.1)+A*i.last B < A*s.2.val

theorem Inside.smallAt (hi : Inside A B s i) (h : Ratio A B) : Small A B s i :=
  lt_of_lt_of_le hi ((div_le_self s.2.property.le h.one).trans
    (le_mul_of_one_le_left s.2.property.le h.one))

theorem Inside.excludes (hi : Inside A B s i) (h : Ratio A B) (ho : Outside A B s i) :
    False := by
  obtain ⟨h₁,_⟩ := hi.mem h
  exact (ho.mem h).1 h₁

theorem Small.within (hi : Small A B s i) (hj : Encloses A s j) : Within A B i j := by
  unfold Small at hi
  unfold Encloses at hj
  rw [Within]
  linarith only [hi,hj,triangle i.center s.1 j.center,radius_flip s.1 j.center]

theorem Small.apart (hi : Small A B s i)
    (hj : A*s.2.val + A*j.last B < radius (j.center-s.1)) : Apart A B i j := by
  unfold Small at hi
  rw [Apart]
  linarith only [hi,hj,triangle j.center i.center s.1,radius_flip j.center i.center]

theorem Small.free (hi : Small A B s i) (hj : Outside A B s j) : Free A B i j :=
  hj.elim (fun ha => Or.inl (hi.apart ha)) (fun ha => Or.inr (Or.inl (hi.within ha)))

theorem apart_excludes (h : Ratio A B) (ha : Flow.Apart A B i j) : ¬Within A B i j := by
  rw [Flow.Apart] at ha
  intro h₀
  rw [Within] at h₀
  linarith only [ha,h₀,hole_bound h j,mul_pos h.pos (i.last_pos h.large.le)]

theorem within_excludes (h : Ratio A B) (ha : Within A B i j) : ¬Within A B j i := by
  intro hb
  linarith only [within_concentric h ha,within_concentric h hb,
    i.first_le h.large.le,j.first_le h.large.le]

theorem MarkAt.within_iff (hm : MarkAt B s k i) (h : Ratio A B) (hf : Free A B j i) :
    Within A B j i ↔ Inside A B s j := by
  obtain ⟨hc,_,hl,hh⟩ := hm.bounds h
  have hs := mul_le_mul_of_nonneg_left hl h.pos.le
  constructor
  · intro hw
    rw [Within,hc] at hw
    exact hw.trans_le hh
  intro hj
  rcases hf with ha|ha|ha
  · rw [Apart,hc] at ha
    exact False.elim (hj.excludes h (Or.inl (by linarith only [ha,hs])))
  · exact ha
  rw [Within,hc,radius_flip] at ha
  exact False.elim (hj.excludes h (Or.inr ((add_le_add le_rfl hs).trans_lt ha)))

theorem MarkAt.encloses_iff (hm : MarkAt B s k i) (h : Ratio A B) (hf : Free A B j i) :
    Within A B i j ↔ Encloses A s j := by
  obtain ⟨hc,_,hl,_⟩ := hm.bounds h
  have hs := mul_le_mul_of_nonneg_left hl h.pos.le
  constructor
  · intro hw
    rw [Within,hc,radius_flip] at hw
    exact (add_le_add le_rfl hs).trans_lt hw
  intro hj
  rcases hf with ha|ha|ha
  · rw [Apart,hc] at ha
    unfold Encloses at hj
    exfalso
    linarith only [ha,hj,hole_bound h j,hs,mul_pos h.pos s.2.property]
  · exact False.elim (((hm.within_iff h (Or.inr (Or.inl ha))).mp ha).excludes h (Or.inr hj))
  exact ha

theorem MarkAt.outside_iff (hm : MarkAt B s k i) (h : Ratio A B) (hf : Free A B j i) :
    ¬Within A B j i ↔ Outside A B s j :=
  ⟨fun hn => (hm.position h hf).resolve_left (mt (hm.within_iff h hf).mpr hn),
    fun ho hw => ((hm.within_iff h hf).mp hw).excludes h ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
