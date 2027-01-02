module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A cell charged in the common chart is either charged in the local chart or lies at a scale large enough to be covered by the global volume estimate. -/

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

variable {u : MeshScale m} {σ : Sensor L}
    {g : Scene L ℓ N v R o σ} {G : Scene L ℓ M w R z σ}
    {r : Issue L n → Prop} {d k : ℕ}
    {s : Query L n ℓ N v R o} {S : Query L n ℓ M w R z}

open March (Band Zone Visit)
open Mesh (capacity)
open Ledger (Stamp)
open Shield.Tree (expense)
open Raw.Gate (list warning registered)
open Frontier (Layout Batch)
variable {α δ β : ℝ} {m₀ : ℕ}

namespace Scene

theorem due_pos (c : Choice R (ranks n R) m₀ α δ β) : 1 ≤ dueAt n R m₀ := by
  have hp : 0 < 1/span R (ranks n R) m₀ := one_div_pos.mpr (zero_lt_one.trans_le c.big)
  have ha : 0 < ratio (ranks n R) (R^2) m₀ :=
    lt_of_lt_of_le (by norm_num) (ratio_large ..)
  have hf : 0 < Archive.fee (1/span R (ranks n R) m₀) (ratio (ranks n R) (R^2) m₀) :=
    Nat.ceil_pos.mpr (by positivity)
  exact (Nat.mul_pos (by decide : 0 < (2:ℕ)) hf).trans_le (Nat.le_add_left _ _)

theorem split_entry (u : MeshScale m)
    (g : Scene L ℓ N v R o σ) (G : Scene L ℓ M w R z σ)
    (r : Issue L n → Prop) (m₀ : ℕ) {X : Space} {a : ℝ}
    (hs : 60 * (span R (ranks n R) m₀ * u.side N) ≤ a)
    (hv : 4*a ≤ v*u.side N)
    (hc : dist X (u.center L (source s.val)) ≤ 5*a)
    (he : s.val = S.val) (hx : x ∈ G.entry r m₀ (2*R) S) :
    x ∈ g.entry r m₀ v s ∨
    u.side (L.level x) ≤ (2*R) * u.side M ∧
      dist (u.center L x) X ≤ 4*u.side (L.level x) ∧
      4*a ≤ u.side (L.level x) := by
  rw [u.entry_iff G,← he] at hx
  rw [u.entry_iff g]
  rcases le_total (u.side (L.level x)) (v*u.side N) with h|h
  · exact Or.inl ⟨hx.1,h,hx.2.2⟩
  refine Or.inr ⟨hx.2.1,?_,hv.trans h⟩
  rw [dist_comm]
  linarith only [hx.2.2,hs,hv,h,hc,u.ball_le g r s m₀,
    dist_triangle X (u.center L (source s.val)) (u.center L x),u.positive (L.level x)]

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
