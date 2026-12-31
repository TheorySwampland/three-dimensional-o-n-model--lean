module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lens.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The charge of the physical pair is bounded by the two-disk lens estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

open Corner.Thin
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

theorem changes (ha : Small a) (hr : r ∈ widths) :
    Changes (left a r) (Edge.lensTip (center a r (r-delta)) (center a r (r+delta))
      (contact a r 1) (contact a r (-1)) (size a r (r-delta)) (size a r (r+delta)) a)
      (right a r \ left a r) (base a r) (left a r) (top a r \ closure (left a r)) := by
  have hh (e : ℝ) (he : e^2 = 1) {z : ℂ} (hz : z ∈ left a r \ base a r) :
      a^15 ≤ dist z (contact a r e) := by
    have hv := away r (contact a r e) z
    rw [(common_line ha hr he).2,dist_comm] at hv
    have ht : z ∉ top a r := fun h => hz.2 ((common a r) ▸ (show z ∈ left a r ∩ top a r from
      ⟨hz.1,h⟩))
    have hp := pow_le_pow_of_le_one ha.1.le
      (ha.2.trans (by norm_num : (1:ℝ)/10000 ≤ 1)) (by decide : 11 ≤ 15)
    linarith only [hv,hp,front hz.1 ht]
  have hl := cap_open a r (r-delta)
  have hu : left a r \ base a r ⊆ Edge.lensTip (center a r (r-delta)) (center a r (r+delta))
      (contact a r 1) (contact a r (-1)) (size a r (r-delta)) (size a r (r+delta)) a := by
    rw [Edge.lensTip,← (lowerPlane ha hr).disk,← (upperPlane ha hr).disk]
    intro z hz
    exact ⟨⟨hz.1,fun h => hz.2 ⟨hz.1,.inl h⟩⟩,le_min (hh 1 (by norm_num) hz)
      (hh (-1) (by norm_num) hz)⟩
  refine ⟨base_open a r,hl,(top_open a r).sdiff isClosed_closure,inter_subset_left,
    disjoint_left.mpr (fun _ hz hy => hy.2 (subset_closure hz)),hu.trans subset_union_left,
    fun _ h => (h.2 h.1).elim,hu,?_⟩
  intro z hz
  have hn : z ∉ left a r := fun h => hz.2 (subset_closure h)
  exact ⟨Or.resolve_right hz.1 (fun h => hn h.1),hn⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H}

theorem price (h : Edge.Lens G) : VacuumPrice G := by
  have h₀ := h (1/10) 4 (by norm_num) (by norm_num)
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h₀
  change 0 < ε at hε
  refine ⟨min ε (1/10000),by positivity,?_⟩
  intro a ha z hz
  have hs : Small a := ⟨ha.1,ha.2.trans (min_le_right ..)⟩
  have hd := lowerPlane hs hz.2
  have hu := upperPlane hs hz.2
  have hk := chord hs hz.2
  rw [scale _ _ hz,fee,Slice.arm,common]
  refine he (show a ∈ Ioc 0 ε from ⟨ha.1,ha.2.trans (min_le_left ..)⟩)
    _ _ _ _ _ _ (on_sphere hd (by norm_num : (1:ℝ)^2 = 1))
    (on_sphere hu (by norm_num)) (on_sphere hd (by norm_num : (-1:ℝ)^2 = 1))
    (on_sphere hu (by norm_num)) ⟨by linarith only [ha.1,hk.1],hk.2⟩
    ⟨by linarith only [hd.size_range.1],by linarith only [hd.size_range.2]⟩
    ⟨by linarith only [hu.size_range.1],by linarith only [hu.size_range.2]⟩
    ?_ _ _ _ ?_
  · rw [dist_eq_norm]
    exact (norm_sub_le ..).trans (by linarith only
      [hd.center_bound,hu.center_bound,hd.size_range.1,hu.size_range.1])
  have hh := changes hs hz.2
  unfold left right at hh
  rw [← hd.disk,← hu.disk]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
