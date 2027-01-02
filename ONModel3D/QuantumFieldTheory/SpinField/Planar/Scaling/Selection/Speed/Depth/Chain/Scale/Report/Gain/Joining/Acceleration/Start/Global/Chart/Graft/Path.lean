module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Graft

/-! The old nodes surrounding one clear insertion form a chain closed under passing to a parent. At most one immediate child can contain the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Graft

open Network Network.Flow
open Network.Flow.Mark.Tree
open Finset
open scoped Classical

variable {A B : ℝ} {s : Finset Item} {i j : Item} {p : Option Item} {C : Item → Prop}

set_option maxHeartbeats 900000


structure Path (A B : ℝ) (s : Finset Item) (C : Item → Prop) : Prop where
  above : ∀ i ∈ s, C i → ∀ j ∈ s, Within A B i j → C j
  ordered : ∀ i ∈ s, C i → ∀ j ∈ s, C j → i = j ∨ Within A B i j ∨ Within A B j i

def covers (C : Item → Prop) : Option Item → Prop
  | none => True
  | some i => C i

def below (A B : ℝ) (p : Option Item) (i : Item) :=
  ∀ j, p = some j → Within A B i j

theorem child_below (hi : i ∈ children A B s p) : below A B p i := by
  intro j hj
  subst p
  exact child_inside hi

theorem sibling (hi : i ∈ children A B s p) (hj : j ∈ children A B s p) :
    ¬ Within A B i j := by
  obtain ⟨hi₀,hi⟩ := mem_children.mp hi
  obtain ⟨hj₀,hj⟩ := mem_children.mp hj
  cases p with
  | none => exact hi _ hj₀
  | some k => exact fun h => hi.2.2 j hj₀ h hj.2.1

theorem position_child (hp : Old s p) (hc : covers C p) :
    position A B s C p ↔ ∀ i ∈ s, C i → ¬below A B p i := by
  cases p with
  | none =>
    exact ⟨fun h i hi ci _ => h i hi ci,
      fun h i hi ci => h i hi ci (fun _ e => nomatch e)⟩
  | some j =>
    refine ⟨fun h i hi ci hd => h.2.2 i hi ci (hd _ rfl),
      fun h => ⟨hp _ rfl,hc,fun i hi ci hij => h i hi ci ?_⟩⟩
    intro k hk
    exact Option.some.inj hk ▸ hij

variable (h : Path A B s C)
include h

theorem Path.unique (hi : i ∈ children A B s p) (h₁ : C i)
    (hj : j ∈ children A B s p) (h₂ : C j) : i = j :=
  (h.ordered _ (mem_children.mp hi).1 h₁ _ (mem_children.mp hj).1 h₂).resolve_right
    (not_or.mpr ⟨sibling hi hj,sibling hj hi⟩)

theorem Path.far (hc : ¬covers C p) (hi : i ∈ children A B s p) : ¬C i := by
  cases p with
  | none => exact (hc trivial).elim
  | some j =>
    obtain ⟨hi₀,hp⟩ := mem_children.mp hi
    exact fun h₁ => hc (h.above _ hi₀ h₁ _ hp.1 hp.2.1)

theorem Path.follow (ha : 1 ≤ A) (hb : 1 ≤ B) (hp : Old s p)
    (hc : covers C p) (hn : ¬ position A B s C p) :
    ∃ i ∈ children A B s p, C i := by
  rw [position_child hp hc] at hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  obtain ⟨hi,hi'⟩ := not_imp.mp hi
  obtain ⟨ci,di⟩ := not_imp.mp hi'
  have di := not_not.mp di
  let t := s.filter fun j => C j ∧ below A B p j
  obtain ⟨j,hj,hmax⟩ := t.exists_max_image (fun j => A*j.last B)
    ⟨i,mem_filter.mpr ⟨hi,ci,di⟩⟩
  obtain ⟨hj,cj,dj⟩ := mem_filter.mp hj
  have hh (k : Item) (hk : k ∈ s) (hjk : Within A B j k) : ¬below A B p k := by
    intro hd
    exact (smaller ha hb hjk).not_ge (hmax k (mem_filter.mpr
      ⟨hk,h.above _ hj cj _ hk hjk,hd⟩))
  refine ⟨j,mem_children.mpr ⟨hj,?_⟩,cj⟩
  cases p with
  | none =>
    exact fun k hk hjk => hh k hk hjk (fun _ h => nomatch h)
  | some l =>
    exact ⟨hp _ rfl,dj _ rfl,fun k hk hjk hkl => hh k hk hjk (by
      intro l' hl
      exact Option.some.inj hl ▸ hkl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Graft
end
