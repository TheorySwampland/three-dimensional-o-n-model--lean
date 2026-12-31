module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Arena
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The rank order gives exactly the earlier disclosures needed in
a local box. Every contributing parent lies in the margin of the
current arena. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Layer.Sensor (pins children)
open Layer (Room)
open Layer.Spot (Fits)
variable {mask : Issue L n → Prop}
    {u w : Query L n ℓ N v R o}

variable {r₀ k m₀ : ℕ} {α δ β : ℝ}
    {D : Frontier.Layout (Query L n ℓ N v R o)}

namespace Scene

open March (Zone Inside Legal Closed)
open Layer (Position Station)
open Layer.Spot (panel station)

variable {g : Scene L ℓ N v R o σ}

    {Z : Zone (g.mesh mask).balls} {hs : Sweep.State (Query L n ℓ N v R o)}
    {l : ℝ} {c : L.Index → Space}

def Before (g : Scene L ℓ N v R o σ) (mask : Issue L n → Prop)
    (u : Query L n ℓ N v R o) (p : Issue L n) : Prop :=
  (L.level (source u.val) < L.level (source p) ∨
    L.level (source u.val) = L.level (source p) ∧ rankOf R mask p < rankOf R mask u.val) ∧
  dist ((g.mesh mask).center u) (point L ℓ N (source p)) ≤
    (g.mesh mask).width u + size m ℓ N (L.level (source p))

theorem Before.earlier (h : g.Before mask u w.val) (ho : g.Order mask D) (hw : Z.use w) :
    Raw.earlier Z D u w := by
  let M := g.mesh mask
  have hh : M.radius u + M.unit w ≤ M.radius w := by
    rcases h.1 with h|⟨he,hr⟩
    · exact M.scale_gap (i := w) (j := u) (size_strict g.positive h)
    exact M.rank_gap (i := w) (j := u) (congrArg (size m ℓ N) he) hr
  have hu : M.radius u < M.radius w :=
    (lt_add_of_pos_right _ (M.unit_pos w)).trans_le hh
  refine ⟨hw,fun he => hu.ne (congrArg M.radius he),?_,hu.le⟩
  rw [ho.split]
  have hd : dist (M.center u) (M.center w) ≤ R*M.side u + M.side w := h.2
  have hh : 1 ≤ (R:ℝ) := M.large
  change ¬ 40*R*(M.side u + M.side w) < dist (M.center u) (M.center w)
  linarith only [hd,mul_le_mul_of_nonneg_right hh (M.positive u).le,
    mul_le_mul_of_nonneg_right hh (M.positive w).le,M.positive u,M.positive w]

theorem Before.query (h : g.Before mask u p) (A : Arena g mask Z a) (hu : Z.use u)
    (hl : L.level (source p) ≤ a)
    (hx : dist Z.z ((g.mesh mask).center u) ≤ Z.outer + (g.mesh mask).radius u/30) :
    allowed L ℓ N v R o (source p) := by
  apply A.query hl
  let M := g.mesh mask
  have h₁ : M.side u ≤ size m ℓ N a := (size_strict g.positive).monotone (A.active u hu)
  have h₂ := (size_strict (ℓ := ℓ) (N := N) g.positive).monotone hl
  have hr : 1 ≤ (R:ℝ) := M.large
  have hh : dist (M.center u) (point L ℓ N (source p)) ≤
      R*M.side u + size m ℓ N (L.level (source p)) := h.2
  refine (dist_triangle _ (M.center u) _).trans ?_
  linarith only [A.paid u hu,A.slack,hx,hh,h₂,
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) R),
    mul_le_mul_of_nonneg_right hr (size_pos m ℓ N a).le,size_pos m ℓ N a]

theorem previous (ho : g.Order mask D) (he : Raw.earlier Z D u w)
    (hf : source w.val ∈ forest L (source u.val) R) :
    w.val ∈ past R mask u.val := by
  let M := g.mesh mask
  have hh : M.radius u ≤ M.radius w := he.2.2.2
  have hl : L.level (source w.val) = L.level (source u.val) := by
    refine le_antisymm (forest_level hf) (le_of_not_gt fun h => ?_)
    have hu := M.scale_gap (j := w) (i := u) (size_strict g.positive h)
    exact hh.not_gt ((lt_add_of_pos_right _ (M.unit_pos u)).trans_le hu)
  obtain ⟨j,hj,hb⟩ := mem_forest.mp hf
  have hj' := hb.descends.same ((mem_group.mp hj).1.trans hl.symm)
  refine mem_filter.mpr ⟨mem_univ _,hj' ▸ hj,?_⟩
  have hs : M.side u = M.side w := congrArg (size m ℓ N) hl.symm
  rcases lt_trichotomy (M.rank u) (M.rank w) with hu|hu|hu
  · exact (hh.not_gt ((lt_add_of_pos_right _ (M.unit_pos u)).trans_le (M.rank_gap hs.symm hu))).elim
  · exact (he.2.2.1 ((ho.split _ _).mpr (M.same u w he.2.1 hs hu))).elim
  exact hu

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
