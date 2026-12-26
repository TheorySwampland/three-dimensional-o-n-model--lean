module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Cluster.Limit

/-! Pair convergence bounds every fixed direct word along the same
filter. The diagonal terms of the crossing and contact averages are
entries of this table with both short windows equal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter Descent
open Cloud (Stage spot)
open Replica.Free (Dose mirrorDose)

variable {ι : Type*} {L : Filter ι} {F G : ι → Stable.Data Bool} {g : ℝ}
    {ν : State} {z : UnitFn} {Δ : ℝ}

theorem Edges.direct_bound (he : Edges L F G g) (p n : List Bool) :
    ∃ M : ℝ, ∀ᶠ t in L, |(F t p n).re| ≤ M := by
  have hs : ∀ᶠ t in L, Stable.Result (F t) := he.surface.mono fun _ h => h.direct
  obtain ⟨M,hM⟩ := Stable.bound_of_pairs hs (fun i j => ⟨outerEdge g i j + 1,
    (he.direct i j).eventually_le_const (lt_add_one _)⟩) p n
  exact ⟨M,hM.mono fun _ hm => (Complex.abs_re_le_norm _).trans hm⟩

theorem Edges.entry_bound (he : Edges L F G g) (i j k l : ℕ) :
    ∃ M : ℝ, ∀ᶠ t in L, |entry (F t) i j k l| ≤ M :=
  he.direct_bound (row i j) (row k l)

theorem direct_contact (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (v : Dose) :
    entry (direct ν z c a v) 2 0 0 2 = contact ν z a v v := rfl

theorem direct_cross_at (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (v : Dose) :
    entry (direct ν z c a v) 2 1 2 1 = cross ν z c a v v := by
  let m := mirrorDose 0 ((wall c).height a.2)
  exact congrArg Complex.re (Cloud.table_perm ν z a.2
    (List.perm_append_comm (l₁ := [spot 0 a, spot 0 a]) (l₂ := [m v]))
    (List.Perm.refl [m (spot 0 a), m (spot 0 a), v]))

theorem direct_single_at (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (v : Dose) :
    entry (direct ν z c a v) 2 0 1 1 = single ν z c a v := rfl

variable {a : ι → Stage} {v : ι → Dose} {c : ℝ}

theorem Edges.contact_bound_at (he : Edges L (fun t => Lower.direct ν z c (a t) (v t)) G g) :
    ∃ M : ℝ, ∀ᶠ t in L, |contact ν z (a t) (v t) (v t)| ≤ M := by
  simpa only [direct_contact] using he.entry_bound 2 0 0 2

theorem Edges.cross_bound_at (he : Edges L (fun t => Lower.direct ν z c (a t) (v t)) G g) :
    ∃ M : ℝ, ∀ᶠ t in L, |cross ν z c (a t) (v t) (v t)| ≤ M := by
  simpa only [direct_cross_at] using he.entry_bound 2 1 2 1

theorem Edges.single_bound_at (he : Edges L (fun t => Lower.direct ν z c (a t) (v t)) G g) :
    ∃ M : ℝ, ∀ᶠ t in L, |single ν z c (a t) (v t)| ≤ M := by
  simpa only [direct_single_at] using he.entry_bound 2 0 1 1

theorem direct_cross (_h : Regular ν z Δ) (c : ℝ) (a : Stage) (v : Dose) :
    entry (direct ν z c a v) 2 1 2 1 = cross ν z c a v v :=
  direct_cross_at ν z c a v

theorem direct_single (_h : Regular ν z Δ) (c : ℝ) (a : Stage) (v : Dose) :
    entry (direct ν z c a v) 2 0 1 1 = single ν z c a v :=
  direct_single_at ν z c a v

theorem Edges.contact_bound (_h : Regular ν z Δ)
    (he : Edges L (fun t => Lower.direct ν z c (a t) (v t)) G g) :
    ∃ M : ℝ, ∀ᶠ t in L, |contact ν z (a t) (v t) (v t)| ≤ M :=
  he.contact_bound_at

theorem Edges.cross_bound (h : Regular ν z Δ)
    (he : Edges L (fun t => Lower.direct ν z c (a t) (v t)) G g) :
    ∃ M : ℝ, ∀ᶠ t in L, |cross ν z c (a t) (v t) (v t)| ≤ M := by
  have _ := h
  exact he.cross_bound_at

theorem Edges.single_bound (_h : Regular ν z Δ)
    (he : Edges L (fun t => Lower.direct ν z c (a t) (v t)) G g) :
    ∃ M : ℝ, ∀ᶠ t in L, |single ν z c (a t) (v t)| ≤ M :=
  he.single_bound_at

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
