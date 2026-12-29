module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array.Functional.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Support
import Mathlib.Tactic.Linarith

/-! Pass from a single family of time filters to both full exterior parities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Set Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (rectangle samplePoint step Whole)
open Light.Frequency (displaced displacedSample order)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open Light
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Row)
open Light.Frequency (order_limit mass displaced_eq_signed)

theorem disjoint_support {a b : ℂ} {δ r : ℝ} {B E : Finset Sweep.Site}
    (hδ : 0 < δ) (hB : Inside a b r B) (hE : Outside a b δ r E)
    (d e : ℕ) : Disjoint (block d B) (block e E) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (hδ.trans_le (hE i.1 (mem_block.mp hj).1 _ (hB i.1 (mem_block.mp hi).1))).ne
    (dist_self _).symm

private theorem digit_commute (hν : IsFreeBoundaryState betaChi ν)
    {s t : Finset Bit} (hd : Disjoint s t)
    (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ) :
    Commute (Edge.digit hν s X) (Edge.digit hν t Y) := by
  have hs : s ⊆ s ∪ t := Finset.subset_union_left
  have ht : t ⊆ s ∪ t := Finset.subset_union_right
  have hc := (Light.Wave.disjoint_commute hd hs ht X Y).map
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row (s ∪ t))).symm
  rw [← Edge.digit_extend hν hs X, ← Edge.digit_extend hν ht Y,
    Commute, SemiconjBy, ← Edge.digit_mul, ← Edge.digit_mul, hc.eq]

/-- The two signed displacement tests are the stride-one filters. -/
theorem FilterEstimate.exterior {hν : IsFreeBoundaryState betaChi ν}
    (h : FilterEstimate hν) : ExteriorEstimate hν := by
  intro a b δ K hδ hK
  obtain ⟨s,hs,he⟩ := h a b δ hδ 1 one_pos
  refine ⟨s,by exact_mod_cast hs,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with κ hκ hκ'
  have hκ₀ : 0 < κ := hκ'
  have hor : Tendsto (fun r => (order κ r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (order_limit hκ₀)
  filter_upwards [hκ K hK, hor.eventually_ge_atTop (8*(mass+1)),
    (tendsto_id.const_mul_atTop hκ₀).eventually_ge_atTop 2]
    with r hr hm hm' B E hB hE T S hT hS odd
  have h₂ : 2 ≤ κ*r := hm'
  have hl : κ*r/2 ≤ (order κ r : ℝ) := by
    unfold order
    linarith only [h₂, Nat.lt_floor_add_one (κ*r)]
  have hu : (order κ r : ℝ) ≤ κ*r := Nat.floor_le (by linarith only [h₂])
  have hc : Commute T S := by
    obtain ⟨d,X,_,rfl⟩ := hT
    obtain ⟨e,Y,_,rfl⟩ := hS
    exact digit_commute hν (disjoint_support hδ hB hE d e) X Y
  have hh := hr (order κ r) (Energy.ticks r s) hl hu le_rfl B E hB hE T S hT hS
    (Slab.signedMap odd _) (Slab.Cancellation.signed odd _ hm)
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le
    (mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
  intro x y hx hy
  refine (RCLike.re_le_norm _).trans ?_
  rw [norm_inner_symm, displaced_eq_signed _ _ _ hc]
  have hb := hh y x
  rw [hy, hx, one_mul, mul_one] at hb
  exact hb

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
