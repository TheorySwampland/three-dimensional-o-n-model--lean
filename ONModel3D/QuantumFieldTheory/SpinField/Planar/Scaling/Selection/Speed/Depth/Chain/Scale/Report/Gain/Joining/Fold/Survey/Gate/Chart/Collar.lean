module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Contain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bound the physical support of a single probe by the width of its own node. Both its interior vertices and its outer spin collar obey the same bound. -/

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

open Shield.Layer (Below)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)

variable {h e l : ℕ} {a₀ b₀ : Site} {T : Finset Site}

open Shield.Layer (Scope)
open Shield.Layer.Sensor (board pins children)
open Shield.Raw (Evidence)
open Shield.Raw.Gate (Recorded ringLetters letters_eq)

variable {B U : Type} {b₁ : U → B} {S : Set Space}

open Shield.Layer (total)
open History (Stage)
open Recovery.Letter (Word)
open MeasureTheory
open Shield.Raw (Weight)

namespace MeshScale

theorem collar (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (s : Query L n ℓ N v R o) {p : Site}
    (hp : p ∈ neighborhood (patch L ℓ (source s.val) R)) :
    dist (u.center L (source s.val)) (u.site ℓ p) ≤ (R+2:ℝ)*u.side N := by
  have he := collar_dist (N := N) hp
  rw [u.raw_distance ℓ N,mul_comm (R+2:ℝ)]
  exact mul_le_mul_of_nonneg_left (he.le.trans
    (mul_le_of_le_one_right (by positivity) (g.small s.property.1))) (u.positive _).le

theorem tree (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (s : Query L n ℓ N v R o) {x : L.Index}
    (hx : x ∈ forest L (source s.val) R) :
    dist (u.center L (source s.val)) (u.center L x) ≤ (R+2:ℝ)*u.side N := by
  have he := forest_dist (N := N) (ℓ := ℓ) g.regular hx
  rw [u.distance ℓ N,mul_comm (R+2:ℝ)]
  refine mul_le_mul_of_nonneg_left (he.le.trans ?_) (u.positive _).le
  exact (mul_le_of_le_one_right (by positivity) (g.small s.property.1)).trans (by linarith)

theorem free (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (s : Query L n ℓ N v R o)
    (ha : ∀ y, dist (u.center L (source s.val)) y ≤ (R+2:ℝ)*u.side N → y ∉ S) :
    (u.reserve ℓ σ b₁ S).Outside (g.dossier d r s).raw (g.dossier d r s).tree :=
  outside (fun _ hp => ha _ (u.collar g s (subset_neighborhood _ hp)))
    (fun _ hx => ha _ (u.tree g s hx))

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
