module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Cone
import Mathlib.Tactic.Linarith

/-! The slit can be widened without changing the omitted caps.
Its cell count depends only on the cone and the number of tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic.Cone

open Metric Set Cut

variable {N A B : Set ℂ} {c x y : ℂ} {d b s t β : ℝ} {k l : ℕ} {g : Chart N c d b k} (u : Cone g β)

def arms (s t : ℝ) := pool N c d s \ u.belt t
def left (s t : ℝ) := u.arms s t ∩ {x | dist x c < g.cross.radius}
def right (s t : ℝ) := u.arms s t ∩ {x | g.cross.radius ≤ dist x c}
def record (s t : ℝ) := u.arms s t ∩ g.heads (4*t)
def unread (s t : ℝ) := u.arms s t \ g.heads (4*t)
def ends (s t : ℝ) := (pool N c d s ∩ u.belt t) ∩ g.heads (2*t)
def rest (s t : ℝ) := (pool N c d s ∩ u.belt t) \ g.heads (2*t)
def sample (s t : ℝ) := pool N c d s \ u.record s t

theorem both (s t : ℝ) : u.left s t ∪ u.right s t = u.arms s t := by
  refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) ?_
  intro x hx
  exact (lt_or_ge (dist x c) g.cross.radius).imp (fun h => ⟨hx,h⟩) fun h => ⟨hx,h⟩

theorem pieces (s t : ℝ) :
    u.unread s t ∪ u.ends s t ∪ u.rest s t = u.sample s t := by
  ext x
  simp only [unread,ends,rest,sample,record,arms,mem_union,mem_inter_iff,mem_sdiff]
  tauto

theorem complete (s t : ℝ) : u.record s t ∪ u.sample s t = pool N c d s := by
  refine Subset.antisymm (union_subset (fun _ hx => hx.1.1) sdiff_subset) ?_
  intro x hx
  by_cases he : x ∈ u.record s t
  · exact .inl he
  exact .inr ⟨hx,he⟩

theorem left_bed : u.left s t ⊆ bed N c d s := by
  intro x hx
  exact Chart.central hx.1.1 (by
    linarith only [g.size,g.cross.mid.2,show dist x c < g.cross.radius from hx.2])

theorem in_bed (hx : x ∈ pool N c d s ∩ u.belt t) : x ∈ bed N c d s := by
  refine Chart.central hx.1 ?_
  have h := (abs_le.mp (show |dist x c - g.cross.radius| ≤ 22*u.r t x from hx.2)).2
  linarith only [h,u.narrow t x,g.cross.mid.2,g.size]

theorem records (ht : 100*t ≤ d) (hb : ball c (2*d) ⊆ B) :
    u.record s t ⊆ B := by
  rintro x ⟨_,p,hp,h⟩
  exact hb (mem_ball.mpr (by
    linarith only [g.size,g.cross.mid.2,g.cross.on p hp,h,ht,dist_triangle x p c]))

def layout (hs : 0 ≤ s) (ht : 100*t ≤ d) (ha : A ⊆ closedBall c (d/4))
    (he : Disjoint N A) (hb : ball c (2*d) ⊆ B) :
    Width.Layout A (bed N c d s) (u.sample s t) B where
  K := u.left s t
  L := u.right s t
  Y := u.record s t
  U := u.unread s t
  E := u.ends s t
  M := u.rest s t
  disjoint := by rw [u.both]; exact (g.separate hs ha he).mono_right sdiff_subset
  apr := (g.separate hs ha he).mono_right sdiff_subset
  left := u.left_bed
  split := disjoint_left.mpr fun x h h' =>
    (show dist x c < g.cross.radius from h.2).not_ge h'.2
  old := by rw [u.both]; exact sdiff_subset
  record := by rw [u.both]; exact inter_subset_left
  away := disjoint_sdiff_self_right
  ends := disjoint_left.mpr fun _ h h' => h.1.2 h'.1.2
  middle := disjoint_left.mpr fun _ h h' => h.elim
    (fun hu => hu.1.2 h'.1.2) fun hh => h'.2 hh.2
  new := u.pieces _ _
  prior := u.records ht hb

theorem sides_gap (ha : A ⊆ closedBall c (d/4)) (hx : x ∈ A ∪ u.left s t)
    (hy : y ∈ u.right s t) : 22*u.r t x ≤ dist x y := by
  have hh : g.cross.radius ≤ dist y c := hy.2
  have ht := dist_triangle y x c
  rw [dist_comm y x] at ht
  rcases hx with hx|hx
  · linarith only [g.cross.mid.1,u.narrow t x,hh,ht,mem_closedBall.mp (ha hx),g.size]
  have he : 22*u.r t x < |dist x c - g.cross.radius| := lt_of_not_ge hx.1.2
  rw [abs_of_neg (sub_neg.mpr (show dist x c < g.cross.radius from hx.2))] at he
  linarith only [hh,ht,he]

theorem ends_gap (ht : 0 < t) (ha : A ⊆ closedBall c (d/4))
    (hx : x ∈ u.ends s t) (hy : y ∈ A ∪ u.unread s t) : 22*u.r t x ≤ dist x y := by
  rcases hy with hy|hy
  · have hh := (abs_le.mp (show |dist x c - g.cross.radius| ≤ 22*u.r t x from hx.1.2)).1
    linarith only [g.size,g.cross.mid.1,hh,u.narrow t x,mem_closedBall.mp (ha hy),dist_triangle x y c]
  have hh := mul_lt_mul_of_pos_left (g.span_head (t := t) hx.2) u.pos
  have hn : 22*u.r t x < 2*t := by
    unfold r
    linarith only [hh,mul_le_mul_of_nonneg_right u.slope_le ht.le,ht]
  obtain ⟨p,hp,he⟩ := hx.2
  by_contra! h
  apply hy.2
  have hd := dist_triangle y x p
  rw [dist_comm y x] at hd
  exact ⟨p,hp,by linarith only [hn,h,hd,he]⟩

theorem carries (ha : A ⊆ closedBall c (d/4)) (he : Disjoint N A) (hb : ball c (2*d) ⊆ B)
    (ht : 0 < t) (hd : 100*t ≤ d) (hl : 22*d < 2^l*t) (hs : 0 < s) (hu : s ≤ β*t) :
    Lift.Carries (512*number k β) l A (bed N c d s) (u.sample s t) B := by
  have hd' : t ≤ d := by linarith only [ht,hd]
  have hsub : bed N c d s ⊆ closedBall c d :=
    (bed_subset g.opened hs.le).trans (inter_subset_right.trans ball_subset_closedBall)
  have hp : A ∪ u.left s t ⊆ closedBall c d :=
    union_subset (ha.trans (closedBall_subset_closedBall (by linarith only [g.size])))
      (u.left_bed.trans hsub)
  have h₁ : u.ends s t ⊆ closedBall c d := fun _ hx => hsub (u.in_bed hx.1)
  have h₂ : u.rest s t ⊆ closedBall c d := fun _ hx => hsub (u.in_bed hx.1)
  refine (u.layout hs.le hd ha he hb).carries
    (u.strip ht hd' hl hb hp (fun _ hx _ hy => u.sides_gap ha hx hy))
    (u.strip ht hd' hl hb h₁ (fun _ hx _ hy => u.ends_gap ht ha hx hy))
    (u.strip ht hd' hl hb h₂ ?_)
  intro x hx y hy
  change y ∉ u.record s t ∪ u.sample s t at hy
  rw [u.complete] at hy
  exact u.mid_gap ht hd' hs hu (u.in_bed hx.1) hx.1.2 hx.2 (fun h => hy (.inl h))


theorem inside (v : View g s t) : v.rest ⊆ u.sample s t := by
  rintro x ⟨hx,he⟩
  refine ⟨hx,?_⟩
  rintro ⟨_,p,hp,hl⟩
  let i : ↥g.cross.points := ⟨p,hp⟩
  apply he
  refine mem_iUnion.mpr ⟨i,mem_closedBall.mpr ?_⟩
  have hh : dist (v.mark i).point p = s := (v.mark i).close
  rw [dist_comm] at hh
  linarith only [v.pos,v.close,hh,hl,dist_triangle x p (v.mark i).point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic.Cone
end
