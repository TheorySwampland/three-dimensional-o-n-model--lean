module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Collar
import Mathlib.Tactic.Linarith

/-! A spatial set beyond the exploration region meets neither an interior spin nor a descendant used by any query. -/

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

open Shield.Layer (Target)
open History (Stage Disclosure)
open Recovery.Letter (Word)

variable {a : List (Stage (Word B m × U))} {m₀ : ℕ} {Q : Ports (L.State B U)}

namespace MeshScale

def Clear (u : MeshScale m) (N v R : ℕ) (o : Space) (S : Set Space) :=
  ∀ y, dist (u.side N • o) y ≤ u.side N * reach v R → y ∉ S

theorem Clear.cell (h : u.Clear N v R o S)
    (hx : dist o (point L ℓ N x) ≤ reach v R) : u.center L x ∉ S :=
  h _ (by rw [u.offset ℓ N]; exact mul_le_mul_of_nonneg_left hx (u.positive _).le)

theorem Clear.spin (h : u.Clear N v R o S)
    (hp : dist o (loc m ℓ N p) ≤ reach v R) : u.site ℓ p ∉ S := by
  apply h
  rw [← u.at_site ℓ N p,dist_smul₀,Real.norm_of_nonneg (u.positive _).le]
  exact mul_le_mul_of_nonneg_left hp (u.positive _).le

theorem Clear.query (h : u.Clear N v R o S)
    (g : Scene L ℓ N v R o σ) (s : Query L n ℓ N v R o) :
    (u.reserve ℓ σ b₁ S).Outside (g.dossier d r s).raw (g.dossier d r s).tree := by
  refine outside (fun p hp => h.spin (g.within s.property
    (collar_dist (subset_neighborhood _ hp)).le)) ?_
  intro x hx
  exact h.cell (g.within s.property ((forest_dist g.regular hx).le.trans
    (mul_le_mul_of_nonneg_right (by linarith) (size_pos ..).le)))

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
