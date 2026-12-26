module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Route
public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Segment

/-! The walk with oriented edge counters and its projection to the vertex
counts. Reversal preserves the projected weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open Weight
open Stiffness.Spectator (unit source)

abbrev Arc (E : Type) := E × Bool
abbrev Record (V E : Type) := (V → ℕ) × (Arc E → ℕ)

variable {N : ℕ+} {V E : Type} [Fintype E] [DecidableEq V] {D : ℝ} (A : Frame N V E D)

def origin (d : Arc E) : V := source A.u A.v d

def dest (d : Arc E) : V := Stiffness.Spectator.target A.u A.v d

def rev (d : Arc E) : Arc E := (d.1, !d.2)

def rate (d : Arc E) : ℝ≥0∞ := ENNReal.ofReal (A.J d.1)

@[simp] theorem origin_rev (d : Arc E) : origin A (rev d) = dest A d := by
  rcases d with ⟨d, _ | _⟩ <;> rfl

@[simp] theorem dest_rev (d : Arc E) : dest A (rev d) = origin A d := by
  rcases d with ⟨d, _ | _⟩ <;> rfl

@[simp] theorem rate_rev (d : Arc E) : rate A (rev d) = rate A d := rfl

def forget : Record V E →+ (V → ℕ) where
  toFun := Prod.fst
  map_zero' := rfl
  map_add' _ _ := rfl

def multiplicity (d : Arc E) : Record V E →+ ℝ≥0∞ where
  toFun m := (m.2 d : ℝ≥0∞)
  map_zero' := by simp
  map_add' _ _ := by simp

variable [Fintype V]

def totalDegree : (V → ℕ) →+ ℕ where
  toFun m := ∑ x, m x
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

@[simp] theorem totalDegree_unit (x : V) : totalDegree (unit x) = 1 := by
  simp [totalDegree, unit, Finset.sum_pi_single']

def graph : Chain V (Arc E) (V → ℕ) where
  s := origin A
  t := dest A
  base := unit
  edge d := scalar (rate A d)
  degree := totalDegree
  rise := totalDegree_unit

/-- A segment with all vertex counts, including the initial and final sites. -/
def segment (x y : V) : Weight (V → ℕ) := (graph A).kernel x y

theorem segment_symm (x y : V) : segment A x y = segment A y x := by
  let C := graph A
  let R : Arc E ≃ Arc E :=
    ⟨rev, rev, fun d => by simp [rev], fun d => by simp [rev]⟩
  have h (n : ℕ) (a b : V) : C.exactLength b n a = C.exactLength a n b := by
    induction n generalizing a b with
    | zero =>
      by_cases he : a = b
      · subst b
        rfl
      · simp [Chain.exactLength, he, Ne.symm he]
    | succ n ih =>
      rw [C.exactLength_last n a b, Chain.exactLength, Chain.next, mul_comm, ← R.sum_comp]
      apply congrArg (C.site b * ·)
      refine Finset.sum_congr rfl fun d _ => ?_
      change C.exactLength (origin A (rev d)) n a *
          (if dest A (rev d) = b then scalar (rate A (rev d)) else 0) =
        if origin A d = b then scalar (rate A d) * C.exactLength a n (dest A d) else 0
      rw [origin_rev, dest_rev, rate_rev, ih, mul_comm, ite_mul, zero_mul]
  exact congrArg series (funext fun n => h n x y)

variable [DecidableEq E]

def recorded : Chain V (Arc E) (Record V E) where
  s := origin A
  t := dest A
  base x := (unit x, 0)
  edge d := scalar (rate A d) * point (0, unit d)
  degree := totalDegree.comp forget
  rise := totalDegree_unit

def tracked (x y : V) : Weight (Record V E) := (recorded A).kernel x y

@[simp] theorem forget_tracked (x y : V) :
    along forget (tracked A x y) = segment A x y := by
  refine (recorded A).kernel_along (graph A) forget rfl rfl (fun _ => rfl) ?_ x y
  exact fun d => by simp [recorded, graph, forget]

theorem mark_edge (d e : Arc E) :
    mark (multiplicity d) ((recorded A).edge e) =
      if e = d then (recorded A).edge e else 0 := by
  by_cases he : e = d
  · simp [recorded, he, mark_mul, multiplicity, unit]
  · simp [recorded, he, Ne.symm he, mark_mul, multiplicity, unit]

theorem tracked_mark (d : Arc E) (x y : V) :
    mark (multiplicity d) (tracked A x y) =
      tracked A x (origin A d) * (recorded A).edge d * tracked A (dest A d) y := by
  refine (recorded A).kernel_mark (multiplicity d) d ?_ ?_ x y
  · intro z
    simp [multiplicity, recorded]
  · exact mark_edge A d

@[simp] theorem forget_edge (d : Arc E) :
    along forget ((recorded A).edge d) = scalar (rate A d) := by
  simp [recorded, forget]


end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
