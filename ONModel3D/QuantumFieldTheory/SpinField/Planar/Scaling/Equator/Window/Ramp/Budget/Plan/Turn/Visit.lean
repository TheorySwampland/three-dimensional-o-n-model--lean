module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Withdraw

/-! The record presented to one center, before either of its outcomes
is known. A previously visited center at this level contributes its
next wall or its just-stopped magnetic answer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale Budget.Geometry
open Trial.Magnetic (Tag old fresh)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)

structure Visit (U : Finset Site) where
  ω : t.Ω U
  i : ℕ
  S : Finset ↥(t.B U)
  z : t.Stops U
  b : ↥(t.B U)
  active : i < t.f
  seen : S ⊆ t.selected ω
  selected : b ∈ t.selected ω
  new : b ∉ S
  sparse : t.Sparse ω i z
  alive : b ∈ t.alive i z
  short : step t.J ≤ margin t.α / 16384
  space : 1024*N^t.σ ≤ t.r

namespace Visit

variable {t} {U : Finset Site} (q : t.Visit U)
    {a : ↥(t.B U)} {j : Tag}

def center (a : ↥(t.B U)) := location t.r q.ω a

def o := q.center q.b
def T := t.inset q.o q.i
def Z := t.wall q.o (q.i+1)
def Q := t.innerWall q.o q.i
def F := t.wall q.o q.i
def cut := t.withdraw q.o q.i
def trial := t.tag U q.ω q.b q.i

def level (a : ↥(t.B U)) := if a ∈ q.S then q.i+1 else q.i

def answer (a : ↥(t.B U)) := t.tag U q.ω a (q.z a).val

def others := (t.selected q.ω).erase q.b

def activeSet := q.others.filter fun a => q.level a ≤ (q.z a).val

def stopped := q.others.filter fun a => (q.z a).val < q.level a

def L := q.activeSet.biUnion fun a => t.wall (q.center a) (q.level a)
def A := q.stopped.image q.answer
def interior := q.A.filter fun j => j.2.1 ⊆ q.T

theorem levels (a : ↥(t.B U)) : q.i ≤ q.level a ∧ q.level a ≤ q.i+1 := by
  unfold level
  split <;> omega

theorem mem_others : a ∈ q.others ↔ a ≠ q.b ∧ a ∈ t.selected q.ω :=
  mem_erase

theorem mem_stopped : a ∈ q.stopped ↔ a ∈ q.others ∧ (q.z a).val < q.level a :=
  mem_filter

theorem mem_active : a ∈ q.activeSet ↔ a ∈ q.others ∧ q.level a ≤ (q.z a).val :=
  mem_filter

theorem mem_A : j ∈ q.A ↔ ∃ a ∈ q.stopped, q.answer a = j := mem_image

theorem mem_L {x : Site} : x ∈ q.L ↔ ∃ a ∈ q.activeSet, x ∈ t.wall (q.center a) (q.level a) :=
  mem_biUnion

theorem absent : q.trial ∉ q.A := by
  intro h
  obtain ⟨a,ha,he⟩ := q.mem_A.mp h
  exact (q.mem_others.mp (q.mem_stopped.mp ha).1).1 (t.tag_index he).1

theorem incoming : q.b ∈ t.selected q.ω ∩ t.alive q.i q.z :=
  mem_inter.mpr ⟨q.selected,q.alive⟩

theorem displayed : q.trial.2.1 ⊆ q.T :=
  t.trial_inset q.active q.selected

theorem bounded : q.Q ⊆ q.T :=
  t.inner_inset q.active q.selected


theorem decompose :
    t.other q.ω q.i q.S q.z q.b = old (truth q.L) ∪ fresh q.A := by
  ext j
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp h
    change j ∈ t.response q.ω a (q.level a) (q.z a) at he
    rw [response] at he
    split at he
    · rename_i hs
      obtain ⟨k,hk,rfl⟩ := mem_image.mp he
      exact mem_union_right _ (Trial.Magnetic.mem_fresh.mpr
        (q.mem_A.mpr ⟨a,q.mem_stopped.mpr ⟨ha,hs⟩,(mem_singleton.mp hk).symm⟩))
    · rename_i hs
      obtain ⟨k,hk,rfl⟩ := mem_image.mp he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
      exact mem_union_left _ (Trial.Magnetic.mem_old.mpr ((mem_truth _ _).mpr
        (q.mem_L.mpr ⟨a,q.mem_active.mpr ⟨ha,not_lt.mp hs⟩,hx⟩)))
  intro h
  rcases mem_union.mp h with ht|ht
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨a,ha,hx⟩ := q.mem_L.mp hx
    obtain ⟨hu,hs⟩ := q.mem_active.mp ha
    unfold level at hs
    exact mem_biUnion.mpr ⟨a,hu,by
      rw [response,ite_eq_right (not_lt.mpr hs)]
      exact Trial.Magnetic.mem_old.mpr ((mem_truth _ _).mpr hx)⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
  obtain ⟨a,ha,rfl⟩ := q.mem_A.mp hk
  obtain ⟨hu,hs⟩ := q.mem_stopped.mp ha
  unfold level at hs
  exact mem_biUnion.mpr ⟨a,hu,by
    rw [response,ite_eq_left hs]
    exact Trial.Magnetic.mem_fresh.mpr (mem_singleton_self _)⟩

end Visit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
