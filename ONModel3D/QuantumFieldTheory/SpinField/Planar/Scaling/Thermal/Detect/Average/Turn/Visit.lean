module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith

/-! The record presented to one center, before either of its outcomes
is known, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale Budget.Geometry
open Trial.Magnetic (Tag old fresh)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)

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
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit

variable {t} {U : Finset Site} (q : t.Visit U)
    {a : ↥(t.B U)} {j : Trial.Magnetic.Tag}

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
    t.other q.ω q.i q.S q.z q.b = Trial.Magnetic.old (truth q.L) ∪ Trial.Magnetic.fresh q.A := by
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

end

section

variable {β : ℝ}

namespace Visit
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit

open Finset StatisticalMechanics Scale Budget.Geometry
open Trial.Magnetic (Tag old fresh)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N} {U : Finset Site} (q : t.Visit U)
    {a : ↥(t.B U)} {j : Trial.Magnetic.Tag}

theorem trial_long :
    1024 * Scale.radius t.r N (t.height q.i) ≤ t.length q.i := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left
    (radius_bound t.resolution.inner t.size.one (Past.height_nonneg t q.i)).2
    (by norm_num : (0:ℝ) ≤ 1024)).trans (t.magnify le_rfl)

theorem trial_short :
    1024 * t.length q.i ≤ t.outerRadius q.i := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (radius_bound t.resolution.inner t.size.one
    (add_nonneg (Past.height_nonneg t q.i) t.resolution.reserve.le)).2
    (by norm_num : (0:ℝ) ≤ 1024)).trans (t.magnify ?_)
  unfold σ
  linarith only [t.resolution.narrow,t.resolution.reserve]

theorem trial_room {x : Site} (hx : x ∈ q.trial.2.1) :
    move x (box (t.length q.i)) ⊆ q.T := by
  intro y hy
  apply t.inset_cover q.active q.selected
  have hd := Bridge.in_cube.mp (Trial.Relay.offset_subset q.o (t.length q.i) hx)
  exact Bridge.in_cube.mpr ((dist_triangle y x _).trans
    ((add_le_add (Bridge.in_cube.mp hy) hd).trans (by exact_mod_cast
      (show t.length q.i + t.length q.i ≤ t.outerRadius q.i by
        have := q.trial_short
        omega))))

theorem trial_open {x : Site} (hx : x ∈ q.trial.2.1) :
    move x (box (t.length q.i / 16)) ⊆ q.T \ q.Q := by
  intro y hy
  refine mem_sdiff.mpr ⟨q.trial_room hx (Bridge.in_cube.mpr
    ((Bridge.in_cube.mp hy).trans (Nat.cast_le.mpr (Nat.div_le_self _ _)))),?_⟩
  intro he
  have hh := q.trial_long
  have hr := radius_pos t.resolution.inner t.size.one (Past.height_nonneg t q.i)
  let s := t.length q.i / 16 + 2 * Scale.radius t.r N (t.height q.i)
  have hd : dist x q.o ≤ (s:ℝ) := by
    rw [show (s:ℝ) = ↑(t.length q.i / 16 : ℕ) + ↑(2 * Scale.radius t.r N (t.height q.i) : ℕ)
      by exact Nat.cast_add _ _]
    exact (dist_triangle x y q.o).trans (add_le_add
      ((dist_comm _ _).trans_le (Bridge.in_cube.mp hy))
      (Bridge.in_cube.mp (t.inner_cube q.o q.i he)))
  exact disjoint_left.mp (Trial.Relay.offset_outside
    (show 2 ≤ t.length q.i by omega) (show 4*s < t.length q.i by unfold s; omega))
      hx (Bridge.in_cube.mpr hd)

end Visit

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
