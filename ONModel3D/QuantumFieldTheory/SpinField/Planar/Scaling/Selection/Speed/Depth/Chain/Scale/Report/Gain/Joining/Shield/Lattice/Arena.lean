module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Queries
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A query can use every lower cell inside a prescribed margin.
Both the initial and the repeated march have this local property. -/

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

structure Arena (g : Scene L ℓ N v R o σ) (mask : Issue L n → Prop)
    (Z : Zone (g.mesh mask).balls) (a : ℕ) where
  top : a ≤ N
  active : ∀ u, Z.use u → L.level (source u.val) ≤ a
  pixels : ∀ p h, Z.use ⟨.inl p,h⟩
  halo : ℝ
  slack : 5*R*size m ℓ N a ≤ halo
  paid : ∀ u, Z.use u → (g.mesh mask).radius u ≤ halo
  within : dist o Z.z + Z.outer + halo ≤ scope v R (size m ℓ N a)

namespace Arena

variable (A : Arena g mask Z a)
include A

theorem permitted {p : Space} (hp : dist Z.z p ≤ Z.outer + A.halo) :
    dist o p ≤ scope v R (size m ℓ N a) := by
  linarith only [dist_triangle o Z.z p,A.within,hp]

theorem room {p : Space} (hp : dist Z.z p ≤ Z.outer + A.halo) :
    dist o p ≤ reach v R := by
  have hu := (A.permitted hp).trans (scope_le _ _ (size_pos ..))
  unfold reach
  linarith only [hu,Nat.cast_nonneg (α := ℝ) R]

theorem query (hi : L.level i ≤ a) (hp : dist Z.z (point L ℓ N i) ≤ Z.outer + A.halo) :
    allowed L ℓ N v R o i := by
  refine ⟨hi.trans A.top,(A.permitted hp).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub_left ((size_strict g.positive).monotone hi) _) (by positivity))

theorem wide (hi : b ≤ a) : 5*size m ℓ N b ≤ A.halo := by
  apply le_trans _ A.slack
  have hr : 1 ≤ (R:ℝ) := Nat.one_le_cast.mpr g.large
  exact mul_le_mul (le_mul_of_one_le_right (by norm_num) hr)
    ((size_strict g.positive).monotone hi) (size_pos ..).le (by positivity)

theorem cell_near {i : L.Index} (hi : L.level i ≤ a)
    (hx : x ∈ L.pixels ℓ i) (h : dist Z.z (loc m ℓ N x) ≤ Z.outer + tick m ℓ N) :
    dist Z.z (point L ℓ N i) ≤ Z.outer + A.halo := by
  have he := pixel_near (N := N) hx
  rw [dist_comm] at he
  linarith only [dist_triangle Z.z (loc m ℓ N x) (point L ℓ N i),he,h,A.wide hi,
    tick_le_size m ℓ N (L.level i),size_pos m ℓ N (L.level i)]

theorem admissible (h : dist Z.z (loc m ℓ N x) ≤ Z.outer + tick m ℓ N) :
    dist o (loc m ℓ N x) ≤ reach v R :=
  A.room (h.trans (add_le_add le_rfl (by
    linarith only [A.wide le_rfl,tick_le_size m ℓ N a,size_pos m ℓ N a])))

theorem pixel_at (h : dist Z.z (loc m ℓ N x) ≤ Z.outer + tick m ℓ N) :
    ∃ p : Pixel L, allowed L ℓ N v R o (.inl p) ∧ x ∈ σ p := by
  obtain ⟨i,hi,hx⟩ := g.cover (Nat.zero_le _) (A.admissible h)
  have he := A.cell_near (hi.le.trans (Nat.zero_le a)) hx h
  rcases i with p|z
  · exact ⟨p,A.query (Nat.zero_le _) he,by rw [g.reads p (A.room he)]; exact hx⟩
  exact (Nat.succ_ne_zero _ hi).elim

end Arena

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
