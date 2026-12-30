module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Algebra
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Parity
import Mathlib.Tactic.Linarith

/-! The two signed strip tests are among the stride-one filters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip

open Filter
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Light.Frequency (order order_limit mass displaced_eq_signed)
open Lower.Duality (disjoint_support)
open Surface.Plane (step)
open scoped Topology

set_option maxHeartbeats 1100000 in
private theorem digit_commute (β : Length.Band)
    {s t : Finset Bit} (hd : Disjoint s t)
    (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ) :
    Commute (Surface.Plane.Edge.digit β s X) (Surface.Plane.Edge.digit β t Y) := by
  have hs : s ⊆ s ∪ t := Finset.subset_union_left
  have ht : t ⊆ s ∪ t := Finset.subset_union_right
  have hc := (Light.Wave.disjoint_commute hd hs ht X Y).map
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row (s ∪ t))).symm
  rw [← Surface.Plane.Edge.digit_extend β hs X, ← Surface.Plane.Edge.digit_extend β ht Y,
    Commute, SemiconjBy, ← Surface.Plane.Edge.digit_mul, ← Surface.Plane.Edge.digit_mul, hc.eq]

set_option maxHeartbeats 1200000 in
/-- The two signed displacement tests are the stride-one filters. -/
theorem FilterEstimate.exterior
    (h : FilterEstimate) : ExteriorEstimate := by
  intro a b δ K hδ hK
  obtain ⟨s,hs,he⟩ := h a b δ hδ 1 one_pos
  refine ⟨s,by exact_mod_cast hs,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with κ hκ hκ'
  have hκ₀ : 0 < κ := hκ'
  have hor : Tendsto (fun r => (order κ r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (order_limit hκ₀)
  obtain ⟨η, hη, hκ⟩ := hκ K hK
  refine ⟨η, hη, ?_⟩
  filter_upwards [hκ, hor.eventually_ge_atTop (8*(mass+1)),
    (tendsto_id.const_mul_atTop hκ₀).eventually_ge_atTop 2]
    with r hr hm hm' β hβ B E hB hE T S hT hS odd
  have h₂ : 2 ≤ κ*r := hm'
  have hl : κ*r/2 ≤ (order κ r : ℝ) := by
    unfold order
    linarith only [h₂, Nat.lt_floor_add_one (κ*r)]
  have hu : (order κ r : ℝ) ≤ κ*r := Nat.floor_le (by linarith only [h₂])
  have hc : Commute T S := by
    obtain ⟨d,X,_,rfl⟩ := hT
    obtain ⟨e,Y,_,rfl⟩ := hS
    exact digit_commute β (disjoint_support hδ hB hE d e) X Y
  have hh := hr β hβ (order κ r) (Energy.ticks r s) hl hu le_rfl B E hB hE T S hT hS
    (Light.Slab.signedMap odd _) (Light.Slab.Cancellation.signed odd _ hm)
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le
    (mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
  intro x y hx hy
  refine (RCLike.re_le_norm _).trans ?_
  rw [norm_inner_symm, displaced_eq_signed _ _ _ hc]
  have hb := hh y x
  rw [hy, hx, one_mul, mul_one] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip
end
