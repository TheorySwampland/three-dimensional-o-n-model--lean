module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Lift

/-! Stop the lifted component inside a single chart when it first reaches the specified radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram
open Scalar (cells Separated)
open Stiffness.Frozen (Wiring)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] {p : Site →+ T} {x y : T}
  {r R k : ℕ} {c u v : Site} {C B : Finset Site} {A : Finset (Finset Site)}
  {β δ : ℝ}

variable {D F ω o : Edge T → Bool}

open QuantumFieldTheory.SpinField.Critical (mem_box_norm)

def localBonds (x : T) (p : Site →+ T) (o : Edge T → Bool) (R : ℕ) :=
  {e ∈ lifted x p o | e.1 ∈ box (R+1) ∧ target e ∈ box (R+1)}

def reached (x : T) (p : Site →+ T) (o : Edge T → Bool) (R : ℕ) : Set Site :=
  {z | (Scalar.graph (localBonds x p o R)).Reachable 0 z}

theorem reached_box : reached x p o R ⊆ (box (R+1) : Set Site) := by
  intro z hz
  change (Scalar.graph _).Reachable 0 z at hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at hz
  cases hz with
  | refl => exact mem_box_norm.mpr (by rw [norm_zero]; positivity)
  | tail _ h =>
    obtain ⟨_, he, ⟨_,rfl⟩ | ⟨rfl,_⟩⟩ := Scalar.graph_adj.mp h
    · exact he.2.2
    exact he.2.1

theorem reached_wire (h : u ∈ reached x p o R) :
    ((wire p).graph o).Reachable (some x) (some (place x p u)) := by
  have hs : localBonds x p o R ⊆ lifted x p o := fun _ he => he.1
  have ht : (Scalar.graph (lifted x p o)).Reachable 0 u :=
    SimpleGraph.Reachable.mono (Scalar.graph_mono hs) h
  have hr := descend ht
  rwa [show place x p 0 = x by simp [place]] at hr

def Far (x y : T) (p : Site →+ T) (R : ℕ) : Prop :=
  ∀ z : Site, y = place x p z → (R:ℝ) ≤ dist 0 z

theorem hits_radius (hy : Far x y p R)
    (hn : some x ∉ (wire p).component o)
    (hr : ((wire p).graph o).Reachable (some x) (some y)) :
    ∃ z ∈ reached x p o R, dist 0 z = (R:ℝ) := by
  by_contra hf
  have hl (u) (hu : u ∈ reached x p o R) : dist 0 u < (R:ℝ) := by
    by_contra! ha
    exact hf (Scalar.graph_intermediate hu ha)

  have lift {b} (hb : ((wire p).graph o).Reachable (some x) b) :
      ∃ u ∈ reached x p o R, b = some (place x p u) := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hb
    induction hb with
    | refl => exact ⟨0, SimpleGraph.Reachable.rfl, by simp [place]⟩
    | @tail a b h ha ih =>
      have hb : b ≠ none := by
        rintro rfl
        exact hn (Wiring.mem_component.mpr
          ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr (h.tail ha)).symm)
      obtain ⟨u,hu,rfl⟩ := ih
      obtain ⟨v,rfl,hv⟩ := neighbor u ha hb
      have h1 := hl u hu
      have h2 : dist 0 v ≤ (R:ℝ) + 1 :=
        (dist_triangle 0 u v).trans (add_le_add h1.le (Scalar.graph_step hv))
      have hu' : u ∈ box (R+1) := reached_box hu
      have hv' : v ∈ box (R+1) := by
        rw [mem_box_norm, ← dist_zero_left, Nat.cast_add, Nat.cast_one]
        exact h2
      refine ⟨v, SimpleGraph.Reachable.trans hu (SimpleGraph.Adj.reachable ?_), rfl⟩
      obtain ⟨e,he,hh⟩ := Scalar.graph_adj.mp hv
      refine Scalar.graph_adj.mpr ⟨e,⟨he,?_⟩,hh⟩
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hu',hv'⟩
      exact ⟨hv',hu'⟩
  obtain ⟨u,hu,he⟩ := lift hr
  exact (hl u hu).not_ge (hy u (Option.some.inj he))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
