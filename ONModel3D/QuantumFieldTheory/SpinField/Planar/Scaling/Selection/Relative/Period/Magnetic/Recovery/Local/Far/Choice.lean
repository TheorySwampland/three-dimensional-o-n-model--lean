module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Chamber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Socket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a lattice box surrounding the packed graph with clearance one in its own coordinates. A second fixed dilation contains the whole annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far

open MeasureTheory Network Network.Flow Filter
open QFTInfra.Foundation (Point)
open Critical
open Placement (Layout)
open Flow.Slot (Mass)
open Grid (edge band)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ} {m : ℕ} {a b : Spacing}
    {D : Finset Site}


structure Halo (F : Network.Flow.Frame κ) (u : ℝ) (b : Spacing) (m : ℕ) where
  inner : Spacing
  lattice : ∃ z : ℤ, inner.val = F.period^z
  small : inner.val ≤ 1
  gap : 2 ≤ b.val * edge m
  inside : inner.val * (edge m * F.ratio.val + 2) < u

theorem choose (F : Network.Flow.Frame κ) (hu : 0 < u) (b : Spacing) (D : Finset Site) :
    ∃ m, D ⊆ box m ∧ Nonempty (Halo F u b m) := by
  obtain ⟨m,hD,hm⟩ := ((Critical.box_tendsto.eventually (eventually_ge_atTop D)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2 / b.val)))).exists
  have hg : 2 ≤ b.val * edge m := (div_le_iff₀' b.property).mp
    (hm.trans (by unfold edge; linarith))
  have hp : 0 < edge m * F.ratio.val + 2 := by
    exact add_pos (mul_pos (Grid.edge_pos m) F.ratio.property) (by norm_num)
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (div_pos hu hp) (inv_lt_one_of_one_lt₀ F.period_gt)
  rw [inv_pow,lt_div_iff₀ hp] at hj
  refine ⟨m,hD,⟨⟨⟨_,inv_pos.mpr (pow_pos F.period_pos j)⟩,⟨-(j:ℤ),?_⟩,
    inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le),hg,hj⟩⟩⟩
  rw [zpow_neg,zpow_natCast]

namespace Halo

variable (H : Halo F u b m)

def zone (F : Network.Flow.Frame κ) (m : ℕ) := band F.ratio.val (edge m) 0

theorem bounds (x : zone F m) : edge m ≤ ‖x.val‖ ∧ ‖x.val‖ < edge m * F.ratio.val := by
  simpa only [zone,band,Set.mem_sdiff,mem_cube,pow_zero,mul_one,Nat.zero_add,pow_one,not_lt,and_comm]
    using x.property

def zoom : Spacing := ⟨H.inner.val*b.val,mul_pos H.inner.property b.property⟩

theorem inner_lt : H.inner.val < u := by
  have hh := mul_pos (Grid.edge_pos m) F.ratio.property
  exact lt_of_le_of_lt (le_mul_of_one_le_right H.inner.property.le
    (show 1 ≤ edge m * F.ratio.val + 2 by linarith)) H.inside

theorem separated (x : zone F m) : H.inner.val * 2 ≤ ‖H.zoom.val • x.val‖ := by
  rw [norm_smul_of_nonneg H.zoom.property.le]
  change _ ≤ H.inner.val * b.val * ‖x.val‖
  exact (mul_le_mul_of_nonneg_left H.gap H.inner.property.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (bounds x).1 H.zoom.property.le)

end Halo

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far
end
