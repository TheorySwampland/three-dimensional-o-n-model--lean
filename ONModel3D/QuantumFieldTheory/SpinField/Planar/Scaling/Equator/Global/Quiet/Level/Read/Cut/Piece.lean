module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Edge
import Mathlib.Tactic.Linarith

/-! The arms, the record on their ends, and the remaining two
parts of the narrow belt. The outer region can be unbounded.
Only the conditioning region is moved inward. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut

open Set Metric

def pool (N : Set ℂ) (c : ℂ) (d s : ℝ) := bed N c d s ∪ outer c d

namespace Chart

variable {N : Set ℂ} {c : ℂ} {d b : ℝ} {k : ℕ} (g : Chart N c d b k)

def arms (s t : ℝ) := pool N c d s \ g.belt t
def left (s t : ℝ) := g.arms s t ∩ {x | dist x c < g.cross.radius}
def right (s t : ℝ) := g.arms s t ∩ {x | g.cross.radius ≤ dist x c}
def record (s t : ℝ) := g.arms s t ∩ g.heads (4*t)
def unread (s t : ℝ) := g.arms s t \ g.heads (4*t)
def ends (s t : ℝ) := (pool N c d s ∩ g.belt t) ∩ g.heads (2*t)
def rest (s t : ℝ) := (pool N c d s ∩ g.belt t) \ g.heads (2*t)
def sample (s t : ℝ) := pool N c d s \ g.record s t

theorem both (s t : ℝ) : g.left s t ∪ g.right s t = g.arms s t := by
  refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) ?_
  intro x hx
  exact (lt_or_ge (dist x c) g.cross.radius).imp (fun h => ⟨hx,h⟩) fun h => ⟨hx,h⟩

theorem pieces (s t : ℝ) :
    g.unread s t ∪ g.ends s t ∪ g.rest s t = g.sample s t := by
  ext x
  simp only [unread,ends,rest,sample,record,arms,mem_union,mem_inter_iff,mem_sdiff]
  tauto

theorem complete (s t : ℝ) : g.record s t ∪ g.sample s t = pool N c d s := by
  refine Subset.antisymm (union_subset (fun _ hx => hx.1.1) sdiff_subset) ?_
  intro x hx
  by_cases he : x ∈ g.record s t
  · exact .inl he
  exact .inr ⟨hx,he⟩

variable {A B : Set ℂ} {s t : ℝ} {x : ℂ}

theorem central (hx : x ∈ pool N c d s) (hr : dist x c ≤ d) : x ∈ bed N c d s :=
  hx.resolve_right fun h => h (mem_closedBall.mpr hr)

theorem left_bed : g.left s t ⊆ bed N c d s := by
  intro x hx
  exact central hx.1.1 (by
    linarith only [g.size,g.cross.mid.2,show dist x c < g.cross.radius from hx.2])

theorem in_bed (hx : x ∈ pool N c d s ∩ g.belt t) : x ∈ bed N c d s := by
  refine central hx.1 ?_
  have h := (abs_le.mp (show |dist x c - g.cross.radius| ≤ 22*g.r t x from hx.2)).2
  linarith only [h,g.narrow t x,g.cross.mid.2,g.size]

theorem records (ht : 100*t ≤ d) (hb : ball c (2*d) ⊆ B) :
    g.record s t ⊆ B := by
  rintro x ⟨_,p,hp,h⟩
  exact hb (mem_ball.mpr (by
    linarith only [g.size,g.cross.mid.2,g.cross.on p hp,h,ht,dist_triangle x p c]))

include g in
theorem separate (hs : 0 ≤ s) (ha : A ⊆ closedBall c (d/4)) (he : Disjoint N A) :
    Disjoint A (pool N c d s) := by
  refine disjoint_left.mpr fun x hx h => ?_
  have hd := mem_closedBall.mp (ha hx)
  have hm := central h (by linarith only [g.size,hd])
  exact disjoint_left.mp he (bed_subset g.opened hs hm).1 hx

def layout (hs : 0 ≤ s) (ht : 100*t ≤ d) (ha : A ⊆ closedBall c (d/4))
    (he : Disjoint N A) (hb : ball c (2*d) ⊆ B) :
    Width.Layout A (bed N c d s) (g.sample s t) B where
  K := g.left s t
  L := g.right s t
  Y := g.record s t
  U := g.unread s t
  E := g.ends s t
  M := g.rest s t
  disjoint := by rw [g.both]; exact (g.separate hs ha he).mono_right sdiff_subset
  apr := (g.separate hs ha he).mono_right sdiff_subset
  left := g.left_bed
  split := disjoint_left.mpr fun x h h' =>
    (show dist x c < g.cross.radius from h.2).not_ge h'.2
  old := by rw [g.both]; exact sdiff_subset
  record := by rw [g.both]; exact inter_subset_left
  away := disjoint_sdiff_self_right
  ends := disjoint_left.mpr fun _ h h' => h.1.2 h'.1.2
  middle := disjoint_left.mpr fun _ h h' => h.elim
    (fun hu => hu.1.2 h'.1.2) fun hh => h'.2 hh.2
  new := g.pieces _ _
  prior := g.records ht hb

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut
end
