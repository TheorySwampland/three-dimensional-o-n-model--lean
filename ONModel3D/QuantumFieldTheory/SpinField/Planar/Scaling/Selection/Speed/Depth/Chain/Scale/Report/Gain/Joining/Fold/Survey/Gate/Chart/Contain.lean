module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Reserve
import Mathlib.Tactic.NormNum

/-! The whole subtree of a local node stays in its closed physical half-cell. This includes the raw spin support of each descendant sensor. -/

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

namespace MeshScale

theorem raw_distance (u : MeshScale m) (ℓ N : ℕ) (x : L.Index) (p : Site) :
    dist (u.center L x) (u.site ℓ p) = u.side N * dist (point L ℓ N x) (loc m ℓ N p) := by
  rw [← u.at_point L ℓ N x,← u.at_site ℓ N p,dist_smul₀,
    Real.norm_of_nonneg (u.positive _).le]

theorem holds (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (hx : allowed L ℓ N v R o x)
    (hs : ∀ y, dist (u.center L x) y ≤ u.side (L.level x)/2 → y ∈ S) :
    u.contained ℓ σ S x := by
  intro j hj
  constructor
  · apply hs
    rw [u.distance ℓ N,← u.ratio ℓ N (L.level x),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (below_near g.regular hj).le (u.positive _).le
  intro p hp
  apply hs
  have h : p ∈ L.pixels ℓ x := by
    cases j with
    | inl q =>
      change p ∈ σ q at hp
      rw [g.pins_eq hx (mem_forest.mpr ⟨x,group_self ..,hj⟩)] at hp
      exact below_pixels g.regular hj ℓ hp
    | inr q => exact (notMem_empty _ hp).elim
  rw [u.raw_distance ℓ N,← u.ratio ℓ N (L.level x),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (pixel_near h).le (u.positive _).le

theorem holds_at (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (hx : L.level x ≤ N)
    (hd : dist (u.side N • o) (u.center L x) ≤ v*u.side N)
    (hs : ∀ y, dist (u.center L x) y ≤ u.side (L.level x)/2 → y ∈ S) :
    u.contained ℓ σ S x := by
  refine u.holds g ⟨hx,?_⟩ hs
  rw [u.offset ℓ N,mul_comm (v:ℝ)] at hd
  exact ((mul_le_mul_iff_right₀ (u.positive _)).mp hd).trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sub_nonneg.mpr (g.small hx))))

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
