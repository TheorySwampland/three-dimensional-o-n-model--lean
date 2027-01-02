module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.TrailOpening

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! For each local candidate retain its exact epoch, the geometric margin from the hole, and the amount available for its share of the total volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Shield.Layer (Issue Sensor Spot)
open Shield.Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m}
    {o z : Space} {a b : ℝ} {x y : L.Index} {p : Site}

open March (Band Visit)
open Raw.Gate (bare list registered)
open Frontier (Batch)
open Real (exp)

variable {σ : Sensor L} {g : Scene L ℓ N v R o σ}
    {α δ β : ℝ} {m₀ k d e t₀ : ℕ}
    {c : Choice R (ranks n R) m₀ α δ β}

namespace Scene

abbrev choices (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (p : g.Plan c k d e t₀) :=
  (list (c.budget (g.mesh (maskAt L n))) p (Nat.cast_nonneg _)).lists

theorem charge_path (c : Choice R (ranks n R) m₀ α δ β) (v : ℕ) :
    Shield.Tree.expense grid v (span R (ranks n R) m₀) α (wideLength v (span R (ranks n R) m₀)) ≤
      Joining.Projection.costAt (decay R (ranks n R) m₀) (coefficient α) v := by
  have hl : 6*Shield.Tree.expense grid v (span R (ranks n R) m₀) α
      (wideLength v (span R (ranks n R) m₀)) ≤
      Joining.Projection.costAt (decay R (ranks n R) m₀) (coefficient α) v :=
    path_cost c.big c.positive.le c.path le_rfl
      (wide_rate (Nat.cast_nonneg _) (zero_lt_one.trans_le c.big)).1
  have h₀ : 0 ≤ Joining.Projection.costAt (decay R (ranks n R) m₀) (coefficient α) v := by
    have h := c.coefficient_pos
    unfold Joining.Projection.costAt
    positivity
  linarith only [h₀,hl]

theorem total_choices (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (p : g.Plan c k d e t₀) :
    Frontier.total (g.choices c p) (gain R δ) ≤
      Joining.Projection.costAt (decay R (ranks n R) m₀) (coefficient α) v :=
  ((list (c.budget (g.mesh (maskAt L n))) p (Nat.cast_nonneg _)).sum
    (c.budget (g.mesh (maskAt L n))).rate).trans (charge_path c v)

set_option maxHeartbeats 1000000 in
theorem choice_bounds (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (p : g.Plan c k d e t₀)
    {I : Finset (Query L n ℓ N v R o)} (hI : I ∈ g.choices c p) :
    (∀ x ∈ I, (e:ℝ) ≤ dist o ((g.mesh (maskAt L n)).center x)) ∧
    (I : Set _).Pairwise (g.mesh (maskAt L n)).apart ∧
    (g.bookAt (maskAt L n) m₀ v I).card ≤ dueAt n R m₀ * I.card ∧
    decay R (ranks n R) m₀ * v ≤ I.card := by
  obtain ⟨hb,hn,hv,_⟩ := registered (c.budget (g.mesh (maskAt L n))) p
    (Nat.cast_nonneg _) hI
  refine ⟨fun x hx => begins (hv x hx) (zero_le_one.trans c.big),hb.split,
    Scene.book_bound (g := g) (r := maskAt L n) c p hI,?_⟩
  have hd := Nat.cast_le (α := ℝ) |>.mpr hn
  rw [Nat.cast_add,Nat.cast_one] at hd
  exact (wide_rate (Nat.cast_nonneg v) (zero_lt_one.trans_le c.big)).1.trans hd

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
