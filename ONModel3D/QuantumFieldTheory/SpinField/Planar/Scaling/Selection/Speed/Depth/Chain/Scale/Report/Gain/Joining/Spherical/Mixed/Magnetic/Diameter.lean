module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Registration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a connected support use the support diameter as a temporary
cutoff. The relative price only grows exponentially in the number
of occupied cells, uniformly in the mesh and the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network Network.Flow
open Projection.Registration (Model)
open Pressure.Geometry (growth)
open Real (log exp)
open scoped Classical

namespace Diameter

variable {κ ι : Type} {F : Frame κ} {m : Model F} {G : Reference.Gas ι}
    {s H r : ℝ} {x : ι → Atlas.Space} {I : Finset ι} {g : Graph}

def span (m : Model F) (H : ℝ) := 1 + m.radius + H

theorem diameter (hc : G.Connected I)
    (hz : ∀ i j, G.clash i j → dist (x i) (x j) ≤ H*s)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) : dist (x i) (x j) ≤ I.card*(H*s) := by
  have he := growth hc hz hj I.card
  rw [min_eq_left (Nat.le_succ _)] at he
  have hu := eq_of_subset_of_card_le (filter_subset _ _) he
  exact (mem_filter.mp (hu.symm.subset hi : i ∈ Pressure.Geometry.near I x j (H*s) I.card)).2

theorem card_one (hc : G.Connected I) : 1 ≤ (I.card:ℝ) := by
  exact_mod_cast card_pos.mpr hc.1

theorem scale_le (m : Model F) (hc : G.Connected I) (hh : 0 ≤ H) (hs : 0 < s) :
    s ≤ span m H * I.card * s := by
  apply le_mul_of_one_le_left hs.le
  have hi : 1 ≤ span m H := by unfold span; linarith only [m.radius_pos,hh]
  exact one_le_mul_of_one_le_of_one_le hi (card_one hc)

theorem cap (hc : G.Connected I) (hu : ∀ i, ‖x i‖ = 1)
    (hz : ∀ i j, G.clash i j → dist (x i) (x j) ≤ H*s)
    (hg : m.Valid x s I g) (hh : 0 ≤ H) (hs : 0 < s) :
    ∃ w, ‖w‖ = 1 ∧ g.Cap F.ratio.val (span m H * I.card * s) w := by
  obtain ⟨i,hi⟩ := hc.1
  refine ⟨x i,hu i,fun j => ?_⟩
  obtain ⟨k,hk,hl⟩ := m.location (⟨g,hg⟩ : m.Label x s I) j
  have ht : m.radius*s + I.card*(H*s) ≤ span m H * I.card * s := by
    unfold span
    linarith only [mul_le_mul_of_nonneg_right (card_one hc) (mul_pos m.radius_pos hs).le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) I.card) hs.le]
  refine ⟨(dist_triangle _ (x k) _).trans ((add_le_add hl (diameter hc hz hk hi)).trans ht),?_⟩
  exact (le_mul_of_one_le_left (g.final_pos F.ratio_ge j).le m.guard_pos).trans
    ((Pocket.radius_bound hg j).trans ((le_add_of_nonneg_right (by positivity)).trans ht))

def cost (m : Model F) (H C : ℝ) :=
  |log C| + |m.exponent| * span m H + |m.toll H|

theorem cost_nonneg (m : Model F) {H : ℝ} (hh : 0 ≤ H) (C : ℝ) : 0 ≤ cost m H C := by
  have hr := m.radius_pos
  unfold cost span
  positivity

theorem reprice (hc : G.Connected I) (hu : ∀ i, ‖x i‖ = 1)
    (hz : ∀ i j, G.clash i j → dist (x i) (x j) ≤ H*s)
    (hg : m.Valid x s I g) (hh : 0 ≤ H) (hs : 0 < s)
    (hr : s ≤ r) (hl : r ≤ span m H * I.card * s) (C : ℝ) :
    C*m.price r g ≤ exp (cost m H C * I.card)*m.price s g := by
  have hp := m.reprice hc hu hz hh hs hr (⟨g,hg⟩ : m.Label x s I)
  refine (mul_le_mul_of_nonneg_right (Real.le_exp_log C) (m.price_pos _ _).le).trans
    ((mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc,Real.rpow_def_of_pos (div_pos (hs.trans_le hr) hs),
    ← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (m.price_pos _ _).le
  have hj : 0 ≤ log (r/s) := Real.log_nonneg ((le_div_iff₀ hs).mpr (by simpa using hr))
  have hk : log (r/s) ≤ span m H * I.card :=
    (Real.log_le_sub_one_of_pos (div_pos (hs.trans_le hr) hs)).trans
      ((sub_le_self _ zero_le_one).trans ((div_le_iff₀ hs).mpr hl))
  have hm := mul_le_mul_of_nonneg_right (le_abs_self m.exponent) hj
  have hn := mul_le_mul_of_nonneg_left hk (abs_nonneg m.exponent)
  have ho := (le_abs_self (log C)).trans (le_mul_of_one_le_right (abs_nonneg _) (card_one hc))
  have ht := mul_le_mul_of_nonneg_right (le_abs_self (m.toll H)) (Nat.cast_nonneg (α := ℝ) I.card)
  unfold cost
  linarith only [hm,hn,ho,ht]

end Diameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
