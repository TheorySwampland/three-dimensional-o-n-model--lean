module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Stopped
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A margin growing with the depth keeps all recursive queries inside
the original finite volume. Membership depends only on the physical
cell and is independent of the observation mask. -/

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

def scope (v R : ℕ) (s : ℝ) := (v:ℝ)+10*R*(1-s)

def allowed (L : Layout m) (ℓ N v R : ℕ) (o : Space) (i : L.Index) : Prop :=
  L.level i ≤ N ∧ dist o (point L ℓ N i) ≤ scope v R (size m ℓ N (L.level i))

abbrev Query (L : Layout m) (n ℓ N v R : ℕ) (o : Space) :=
  {p : Issue L n // allowed L ℓ N v R o (source p)}

def name : Query L n ℓ N v R o ↪ Issue L n := ⟨Subtype.val,Subtype.val_injective⟩

def reach (v R : ℕ) := (v:ℝ) + 20*R

structure Scene (L : Layout m) (ℓ N v R : ℕ) (o : Space) (σ : Sensor L) :
    Prop extends Territory L ℓ N o (reach v R) where
  separate : L.Separate
  big : 100 ≤ R
  positive : 0 < m
  inside : ∀ x, dist o (loc m ℓ N x) ≤ reach v R → x ∈ L.region
  reads : ∀ p : Pixel L, dist o (point L ℓ N (.inl p)) ≤ reach v R →
    σ p = L.pixels ℓ (.inl p)
  disjoint : ∀ p q x, x ∈ σ p → x ∈ σ q → p = q

namespace Scene

variable (g : Scene L ℓ N v R o σ)

theorem scope_le (v R : ℕ) {s : ℝ} (hs : 0 < s) : scope v R s ≤ (v:ℝ)+10*R := by
  unfold scope
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hs.le]

include g

theorem large : 0 < R := lt_of_lt_of_le (by decide) g.big

theorem small (h : L.level i ≤ N) : size m ℓ N (L.level i) ≤ 1 :=
  ((size_strict g.positive).monotone h).trans_eq (size_self ..)

theorem within {o' : Space} (hi : allowed L ℓ N v R o i)
    (hx : dist (point L ℓ N i) o' ≤ (R+2:ℝ)*size m ℓ N (L.level i)) :
    dist o o' ≤ reach v R := by
  have hu := hi.2.trans (scope_le _ _ (size_pos ..))
  have hh := hx.trans (mul_le_of_le_one_right (by positivity) (g.small hi.1))
  have hR : 100 ≤ (R:ℝ) := by exact_mod_cast g.big
  unfold reach
  linarith only [dist_triangle o (point L ℓ N i) o',hu,hh,hR]

theorem covered (hi : allowed L ℓ N v R o i) :
    dist o (point L ℓ N i) ≤ reach v R :=
  g.within hi (by rw [dist_self]; exact mul_nonneg (by positivity) (size_pos ..).le)

theorem raised : Raised (name (L := L) (ℓ := ℓ) (N := N) (n := n) (v := v) (R := R) (o := o)) ℓ N := by
  intro t a ht ha
  obtain ⟨j,hj,h⟩ := g.above ha ht (g.covered t.property)
  have hh := below_near (ℓ := ℓ) (N := N) g.regular h
  rw [hj,dist_comm] at hh
  exact ⟨j,hj,hh.le.trans (half_le_self (size_pos ..).le)⟩

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
