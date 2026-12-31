module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Distance
import Mathlib.Tactic.Linarith

/-! Relate the scales of the task mesh to complete subtrees in
the physical layout. Center estimates imply both separation of
unrelated boxes and containment of every finer alarm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset StatisticalMechanics
open Shield.Lattice (Mesh Space)
open Issue (source)
open Experiment (Layout)
open scoped Classical

variable {m n k r₀ : ℕ} {L : Layout m} {R c : ℝ}
    {T : Type} {D : Frontier.Layout T} {q : T → Spot L n}
    {M : Mesh T R k} {p : ScaleMap M c r₀}
    {i j : T}

structure Room (q : T → Spot L n) (M : Mesh T R k) (p : ScaleMap M c r₀)
    (D : Frontier.Layout T) where
  cell : L.Index → Space
  level : ∀ i j, D.level i < D.level j →
    L.level (source (q j).home) < L.level (source (q i).home)
  inside : ∀ i, ∀ j ∈ (q i).tree, L.level j ≤ L.level (source (q i).home)
  center : ∀ i, cell (source (q i).home) = M.center i
  raw : ∀ i, ∀ j ∈ neighborhood (q i).raw, dist (M.center i) (p.loc j) ≤ 2*M.width i
  tree : ∀ i, ∀ j ∈ (q i).tree, dist (M.center i) (cell j) ≤ 2*M.width i
  spin : ∀ i j, dist (M.center i) (p.loc j) ≤ M.width i → j ∈ (q i).raw
  node : ∀ i j, L.level j ≤ L.level (source (q i).home) →
    dist (M.center i) (cell j) ≤ M.width i → j ∈ (q i).tree
  split : ∀ i j, D.apart i j ↔ M.apart i j

namespace Room

variable (r : Room q M p D)

include r in
theorem separate (h : D.apart i j) (x : Space) (hi : dist (M.center i) x ≤ 2*M.width i)
    (hj : dist (M.center j) x ≤ 2*M.width j) : False := by
  have he := (r.split _ _).mp h
  unfold Mesh.apart at he
  rw [mul_add] at he
  have hh : 40*(M.width i + M.width j) < dist (M.center i) (M.center j) := by
    unfold Mesh.width
    linarith only [he]
  linarith only [hh,hi,hj,M.width_pos i,M.width_pos j,
    dist_triangle (M.center i) x (M.center j),dist_comm x (M.center j)]

include r in
theorem apart (h : D.apart i j) : (q j).Apart (q i) where
  raw := disjoint_left.mpr fun x hx hy =>
    r.separate h (p.loc x) (r.raw _ _ (subset_neighborhood _ hy)) (r.raw _ _ hx)
  tree := disjoint_left.mpr fun x hx hy => r.separate h (r.cell x) (r.tree _ _ hy) (r.tree _ _ hx)

include r in
theorem within (hl : D.level i < D.level j)
    (hd : dist (M.center i) (M.center j) + 2*M.width j ≤ M.width i) :
    neighborhood (q j).raw ⊆ (q i).raw ∧ (q j).tree ⊆ (q i).tree := by
  have h (x : Space) (hx : dist (M.center j) x ≤ 2*M.width j) :=
    (dist_triangle (M.center i) (M.center j) x).trans ((add_le_add le_rfl hx).trans hd)
  exact ⟨fun _ hx => r.spin _ _ (h _ (r.raw _ _ hx)),
    fun _ hx => r.node _ _ ((r.inside _ _ hx).trans (r.level _ _ hl).le) (h _ (r.tree _ _ hx))⟩

def region (r : Room q M p D) : Frontier.Region D L.Index r₀ :=
  p.region (fun _ _ h => (r.split _ _).mp h) (fun i => (q i).tree)
    (fun _ _ h => (r.apart h).tree.symm)

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
