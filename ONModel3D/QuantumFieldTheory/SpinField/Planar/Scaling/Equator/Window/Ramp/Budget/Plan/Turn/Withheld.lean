module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Pair

/-! The inputs to the restoration inequality after both boundary
comparisons. They are stated before selecting a restored panel and
refer to the same deterministic set of retained sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

namespace Visit

open Finset StatisticalMechanics Scale Budget.Geometry
open Trial.Magnetic (Tag old fresh)
open Trial.Magnetic (localH labels)
open Trial.Substitute (Comparison Generated remain)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U : Finset Site} (q : t.Visit U)
    {a : ↥(t.B U)} {j : Tag}

def sources (J P : Finset Site) :=
  P ∪ (J ∪ q.L) ∪ q.F ∪ q.A.biUnion fun j => j.2.1

structure Withheld (W : Finset Site) (μ : State) (X : ℝ)
    (V J P : Finset Site) (Y₀ Y : Panel) (B : ℝ) : Prop where
  comparison : Comparison (localH μ X V) (old (truth P))
    (labels (White.labels (J ∪ q.L) (remain Y₀ Y q.cut)) q.A) (old (truth q.F))
    (fresh {q.trial}) (old (truth q.Z)) (t.continuation q.i) (B/N^9)
  generated : Generated (q.sources J P) (remain Y₀ Y q.cut)
    (old (truth P) ∪ (labels (White.labels (J ∪ q.L) (remain Y₀ Y q.cut)) q.A ∪ old (truth q.F)))
  inside : q.sources J P ⊆ V
  room : ∀ x ∈ q.cut, move x (box (t.reopen q.i + 1)) ⊆ W
  clear : ∀ x ∈ q.cut, Disjoint (q.sources J P) (move x (box (t.reopen q.i + 1)))
  previous : J ∪ q.L ⊆ J ∪ W
  current : q.F ⊆ W
  magnetic : ∀ j ∈ q.A, j.2.1 ⊆ W
  removed : q.cut ⊆ W

theorem positive : 0 ≤ t.continuation q.i := (keep_pos t.size.base ..).le

theorem unit : t.continuation q.i ≤ 1 := by
  have h := t.resolution.level t.stop q.active
  exact (h.profile.keep_lt_one h.large h.start h.finish).le

theorem Withheld.free {q : t.Visit U} {W V J P : Finset Site} {μ : State} {X B : ℝ}
    {Y₀ Y : Panel} (h : q.Withheld W μ X V J P Y₀ Y B) :
    ∀ x ∈ q.cut, Disjoint (q.sources J P) (move x (box (t.reopen q.i))) :=
  fun x hx => (h.clear x hx).mono_right (fun _ hy => Bridge.in_cube.mpr
    ((Bridge.in_cube.mp hy).trans (Nat.cast_le.mpr (Nat.le_succ _))))

end Visit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
