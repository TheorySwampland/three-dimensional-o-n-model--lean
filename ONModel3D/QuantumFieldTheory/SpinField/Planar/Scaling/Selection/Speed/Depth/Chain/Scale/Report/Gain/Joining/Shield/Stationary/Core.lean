module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Outside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At the price scale every cell whose subtree meets a task lies in
one fixed central cube. Its size is independent of the unpriced
restart depth, including the scene one level below the prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Stationary

open Shield.Lattice (Space size size_pos size_strict size_later point Scene Query
  forest_dist below_near axis_norm reach size_self)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Layer (Issue)

variable {m ℓ n d N k b r₀ R v i : ℕ}
    {o : Space} {L : Experiment.Layout m} {σ : Layer.Sensor L}
    (g : Scene L ℓ N v R o σ) (mask : Issue L n → Prop)
    {I : Finset (Query L n ℓ N v R o)}
    {M : Layout (Query L n ℓ N v R o)}
    {hr : r₀ ≤ R} {ho : g.Order mask M}
    {E : Epoch L (g.dossier d mask) M N k d}
    {ha : (I : Set (Query L n ℓ N v R o)).Pairwise M.apart}

local notation "F₀" => Frames.slice (frames (Scene.room g d ho hr) E) I ha


def core (m i v R : ℕ) (o : Space) :=
  ⌈(Shield.Lattice.reach v R + dist o 0) * (width m : ℝ)^i + 1⌉₊

theorem within {x y : L.Index} {u : Query L n ℓ N v R o}
    (hn : N ≤ L.level y + i) (hx : x ∈ (g.dossier d mask u).tree)
    (hy : x ∈ below L y) : L.slot y ∈ box (core m i v R o) := by
  have hs := (size_strict (ℓ := ℓ) (N := N) g.positive).monotone hn
  rw [size_later,size_self] at hs
  have hx' : dist o (point L ℓ N x) ≤ Shield.Lattice.reach v R :=
    g.within u.property ((forest_dist g.regular hx).le.trans
      (mul_le_mul_of_nonneg_right (by linarith) (size_pos ..).le))
  have hy' := below_near (ℓ := ℓ) (N := N) g.regular (mem_below.mp hy)
  have ht : size m ℓ N (L.level y) * ‖L.slot y‖ ≤
      Shield.Lattice.reach v R + dist o 0 + size m ℓ N (L.level y)/2 := by
    rw [← axis_norm (size_pos ..)]
    change dist (point L ℓ N y) 0 ≤ _
    rw [dist_comm] at hx'
    linarith only [hx',hy',dist_triangle (point L ℓ N y) (point L ℓ N x) o,
      dist_triangle (point L ℓ N y) o 0]
  have hu : 0 ≤ Shield.Lattice.reach v R + dist o 0 := by unfold Shield.Lattice.reach; positivity
  refine Critical.mem_box_norm.mpr (le_trans ?_
    (Nat.le_ceil ((Shield.Lattice.reach v R + dist o 0) * (width m:ℝ)^i + 1)))
  apply le_of_mul_le_mul_left _ (size_pos m ℓ N (L.level y))
  rw [mul_add,mul_one,mul_left_comm]
  exact ht.trans (add_le_add (le_mul_of_one_le_right hu hs) (half_le_self (size_pos ..).le))

theorem removed {Z : Finset Site} (hn : N ≤ k+2+i)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    {z : ↥Z} (ht : z ∈ (F₀).removed (shadows hz)) :
    z.val ∈ box (core m i v R o) := by
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp ht
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (mem_filter.mp hu).2
  exact within (d := d) g mask (u := u) (y := root hz z) hn hy hx

end Physical.Stationary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
