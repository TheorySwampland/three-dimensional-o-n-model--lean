module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Dossier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Geometry
import Mathlib.Tactic.Linarith

/-! The physical tasks give a common spatial room and epoch. The stop
layer for each price is the same one used in the recursive screen. -/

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

variable (g : Scene L ℓ N v R o σ)

def mesh (mask : Issue L n → Prop) : Mesh (Query L n ℓ N v R o) R (ranks n R) :=
  tasks name mask ℓ N g.positive g.large

def mapAt (mask : Issue L n → Prop) (hr : r₀ ≤ R) :
    Layer.ScaleMap (g.mesh mask) (tick m ℓ N) r₀ :=
  scaled name mask ℓ N g.positive g.large hr

structure Order (g : Scene L ℓ N v R o σ) (mask : Issue L n → Prop)
    (D : Frontier.Layout (Query L n ℓ N v R o)) : Prop where
  rank : ∀ u, D.level u = epoch N (source u.val)
  split : ∀ u w, D.apart u w ↔ (g.mesh mask).apart u w

def room (d : ℕ) (h : g.Order mask D) (hr : r₀ ≤ R) :
    Room (g.dossier d mask) (g.mesh mask) (g.mapAt mask hr) D where
  cell := point L ℓ N
  level u w he := by
    rw [h.rank,h.rank,epoch,epoch] at he
    change L.level (source w.val) < L.level (source u.val)
    omega
  inside _ _ hj := forest_level hj
  center _ := rfl
  raw u j hj := by
    have hu := collar_dist (N := N) (i := source u.val) (R := R) (ℓ := ℓ) hj
    have hR : 100 ≤ (R:ℝ) := by exact_mod_cast g.big
    refine hu.le.trans ?_
    change _ ≤ 2*((R:ℝ)*size m ℓ N (L.level (source u.val)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hR]) (size_pos ..).le
  tree u j hj := by
    have hu := forest_dist (ℓ := ℓ) (N := N) (i := source u.val) (R := R) g.regular hj
    have hR : 100 ≤ (R:ℝ) := by exact_mod_cast g.big
    refine hu.le.trans ?_
    change _ ≤ 2*((R:ℝ)*size m ℓ N (L.level (source u.val)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hR]) (size_pos ..).le
  spin u _ he := g.spin u.property he
  node u _ hl he := g.node u.property hl he
  split := h.split

variable {g}

theorem Order.epoch_at (h : g.Order mask D) (he : D.pivot = N-k)
    (hl : D.last = N+1-d) (hd : 0 < d) :
    Frontier.Letter.Physical.Epoch L (g.dossier d mask) D N k d where
  pivot := he
  rank := h.rank
  top u := u.property.1
  above u hu := by
    rw [h.rank,epoch,hl] at hu
    have ht := u.property.1
    change L.level (source u.val) ≤ N at ht
    have ha : d ≤ L.level (source u.val) := by omega
    constructor
    · intro j hj
      change L.level (source u.val) - d < L.level j
      rw [(mem_group.mp hj).1]
      omega
    intro j hj
    have hh : L.level j+d = L.level (source u.val) := (mem_filter.mp hj).2.1
    change L.level (source u.val)-d ≤ L.level j
    omega

theorem order_at (g : Scene L ℓ N v R o σ) (c : Choice R (ranks n R) m₀ α δ β)
    (mask : Issue L n → Prop) (pivot last : ℕ) :
    g.Order mask (course (folder c g.positive g.raised mask) pivot last) :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
