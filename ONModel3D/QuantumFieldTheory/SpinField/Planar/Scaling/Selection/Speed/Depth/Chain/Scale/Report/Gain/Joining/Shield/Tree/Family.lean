module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Join

/-! Enumerate the permitted binary trees down to
a fixed cutoff. The family depends on the candidate geometry
alone. Each first leaf specifies one task in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status Witness exposed)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

variable {w u v : Witness T}

def point (i : T) : Witness T := ⟨{i},∅,0⟩

def group (I : Finset T) : Witness T := ⟨∅,I,1⟩

def pairs (G : Grid E) (z : E) (r : ℝ) :=
  let U := G.net z (2*r) (r/256)
  (U ×ˢ U).filter fun t => dist z t.1 ≤ 3*r ∧ dist z t.2 ≤ 3*r ∧ Far r t.1 t.2

theorem mem_pairs : (x,y) ∈ pairs G z r ↔ Child G z r x ∧ Child G z r y ∧ Far r x y := by
  simp only [pairs,mem_filter,mem_product,Child]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2.1⟩,h.2.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1.1⟩,h.1.2,h.2.1.2,h.2.2⟩⟩

variable [Fintype T]

def family (G : Grid E) (B : Balls T E) (m : ℕ) :
    ℕ → E → ℝ → Finset (Witness T)
  | 0, _, _ => ∅
  | n+1, z, r =>
    ((eligible B z r 1).image point ∪ {group (eligible B z r (2*m))}) ∪
      (pairs G z r).biUnion fun t =>
        join (family G B m n t.1 (r/256)) (family G B m n t.2 (r/256))

theorem mem_family : w ∈ family G B m (n+1) z r ↔
    ((∃ i ∈ eligible B z r 1, point i = w) ∨ w = group (eligible B z r (2*m))) ∨
      ∃ x y, (Child G z r x ∧ Child G z r y ∧ Far r x y) ∧
        ∃ u ∈ family G B m n x (r/256), ∃ v ∈ family G B m n y (r/256), merge u v = w := by
  simp only [family,mem_union,mem_image,mem_singleton,mem_biUnion,Prod.exists,
    mem_pairs,mem_join]

theorem support (hw : w ∈ family G B m n z r) (hr : 0 < r) :
    InBox B z r w.low ∧ InBox B z r w.high := by
  induction n generalizing w z r with
  | zero => simp [family] at hw
  | succ n ih =>
    rcases mem_family.mp hw with (⟨i,hi,rfl⟩|rfl)|⟨x,y,⟨hx,hy,_⟩,u,hu,v,hv,rfl⟩
    · refine ⟨?_,fun _ h => (notMem_empty _ h).elim⟩
      intro j hj
      obtain rfl : j = i := mem_singleton.mp hj
      exact (mem_eligible.mp hi).1
    · exact ⟨fun _ h => (notMem_empty _ h).elim,box_eligible _ _ _ _⟩
    obtain ⟨ul,uh⟩ := ih hu (div_pos hr (by norm_num))
    obtain ⟨vl,vh⟩ := ih hv (div_pos hr (by norm_num))
    exact ⟨fun i hi => (mem_union.mp hi).elim (ul.parent hr hx i) (vl.parent hr hy i),
      fun i hi => (mem_union.mp hi).elim (uh.parent hr hx i) (vh.parent hr hy i)⟩

theorem separate (hr : 0 < r) (hf : Far r x y)
    (hu : u ∈ family G B m n x (r/256)) (hv : v ∈ family G B m n y (r/256)) :
    Disjoint u.low v.low ∧ Disjoint u.high v.high := by
  obtain ⟨hl,hh⟩ := support hu (div_pos hr (by norm_num))
  obtain ⟨hl',hh'⟩ := support hv (div_pos hr (by norm_num))
  exact ⟨hl.separate hl' hf,hh.separate hh' hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
