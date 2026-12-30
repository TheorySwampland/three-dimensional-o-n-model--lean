module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Mark
import Mathlib.Tactic.Linarith

/-! The physical slit omits entire closed disks around the
displaced marks. The omitted disks cover every site in the
record, and each fits in its own fixed frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut

open Set Metric

variable {N A : Set ℂ} {c x : ℂ} {d b s t : ℝ} {k : ℕ} {g : Chart N c d b k}

structure View (g : Chart N c d b k) (s t : ℝ) where
  inward : 0 < s
  small : s ≤ b*t
  pos : 0 < t
  fine : 100*t ≤ b*d
  mark : g.Marks s

namespace View

variable (v : View g s t)

def window (i : ↥g.cross.points) := ball (v.mark i).point (b*d)
def cap (i : ↥g.cross.points) := closedBall (v.mark i).point (6*t)
def piece (i : ↥g.cross.points) := pool N c d s ∩ ball (v.mark i).point (6*t)
def rest := pool N c d s \ ⋃ i, v.cap i

include v in
theorem thin : 100*t ≤ d := by linarith only [v.fine,g.budget,g.size]

include v in
theorem close : s ≤ t := by
  linarith only [v.small,mul_le_mul_of_nonneg_right g.slope_le v.pos.le,v.pos]

theorem opened : IsOpen v.rest :=
  ((bed_open N c d s).union isClosed_closedBall.isOpen_compl).sdiff
    (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)

theorem inside : v.rest ⊆ g.sample s t := by
  rintro x ⟨hx,he⟩
  refine ⟨hx,?_⟩
  rintro ⟨_,p,hp,hl⟩
  let i : ↥g.cross.points := ⟨p,hp⟩
  apply he
  refine mem_iUnion.mpr ⟨i,mem_closedBall.mpr ?_⟩
  have hh : dist (v.mark i).point p = s := (v.mark i).close
  rw [dist_comm] at hh
  linarith only [v.pos,v.close,hh,hl,dist_triangle x p (v.mark i).point]

variable {i j : ↥g.cross.points}

theorem distance (hx : x ∈ v.window i) : dist x i.val < 2*(b*d) := by
  have hw : dist x (v.mark i).point < b*d := mem_ball.mp hx
  linarith only [dist_triangle x (v.mark i).point i.val,(v.mark i).close,
    hw,v.close,v.fine,v.pos]

theorem spacing (h : i ≠ j) : Disjoint (v.window i) (v.window j) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have hi := v.distance hx
  rw [dist_comm] at hi
  have hd := g.separated i.val i.property j.val j.property (fun he => h (Subtype.ext he))
  linarith only [dist_triangle i.val x j.val,hd,hi,v.distance hy,mul_pos g.pos g.size]

theorem inner (i : ↥g.cross.points) : v.window i ⊆ ball c d := by
  intro x hx
  exact mem_ball.mpr (by linarith only [v.distance hx,g.cross.on i.val i.property,
    g.cross.mid.2,g.size,g.budget,dist_triangle x i.val c])

theorem away (ha : A ⊆ closedBall c (d/4)) (i : ↥g.cross.points) :
    Disjoint A (v.window i) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have hh := v.distance hy
  rw [dist_comm] at hh
  linarith only [hh,mem_closedBall.mp (ha hx),dist_triangle i.val x c,
    g.cross.on i.val i.property,g.cross.mid.1,g.budget,g.size]

theorem cap_sub (i : ↥g.cross.points) : v.cap i ⊆ v.window i :=
  closedBall_subset_ball (by linarith only [v.pos,v.fine])

theorem piece_sub (i : ↥g.cross.points) : v.piece i ⊆ v.window i ∩ pool N c d s :=
  fun _ hx => ⟨v.cap_sub i (ball_subset_closedBall hx.2),hx.1⟩

theorem omitted (i : ↥g.cross.points) : Disjoint v.rest (v.piece i) :=
  disjoint_left.mpr fun _ hx hy =>
    hx.2 (mem_iUnion.mpr ⟨i,ball_subset_closedBall hy.2⟩)

theorem local_pool (i : ↥g.cross.points) :
    pool N c d s ∩ v.window i = (v.mark i).side ∩ v.window i := by
  refine Eq.trans ?_ (v.mark i).local_eq
  exact Subset.antisymm (fun _ hx => ⟨Chart.central hx.1
    (mem_ball.mp (v.inner i hx.2)).le,hx.2⟩) (fun _ hx => ⟨Or.inl hx.1,hx.2⟩)

theorem piece_eq (i : ↥g.cross.points) :
    v.piece i = (v.mark i).side ∩ ball (v.mark i).point (6*t) := by
  have hs : ball (v.mark i).point (6*t) ⊆ v.window i :=
    ball_subset_closedBall.trans (v.cap_sub i)
  have he := congrArg (fun S => S ∩ ball (v.mark i).point (6*t)) (v.local_pool i)
  simpa only [piece,inter_assoc,inter_eq_self_of_subset_right hs] using he

theorem rest_eq (i : ↥g.cross.points) :
    v.rest ∩ v.window i = ((v.mark i).side \ v.cap i) ∩ v.window i := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨⟨hx,he⟩,hw⟩
    obtain ⟨hn,_⟩ := (v.local_pool i).le (show x ∈ pool N c d s ∩ v.window i from ⟨hx,hw⟩)
    exact ⟨⟨hn,fun h => he (mem_iUnion.mpr ⟨i,h⟩)⟩,hw⟩
  rintro x ⟨⟨hx,he⟩,hw⟩
  obtain ⟨hn,_⟩ := (v.local_pool i).ge (show x ∈ (v.mark i).side ∩ v.window i from ⟨hx,hw⟩)
  refine ⟨⟨hn,?_⟩,hw⟩
  intro h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  by_cases hm : i = j
  · exact he (hm.symm ▸ hj)
  exact disjoint_left.mp (v.spacing hm) hw (v.cap_sub j hj)

end View

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut
end
