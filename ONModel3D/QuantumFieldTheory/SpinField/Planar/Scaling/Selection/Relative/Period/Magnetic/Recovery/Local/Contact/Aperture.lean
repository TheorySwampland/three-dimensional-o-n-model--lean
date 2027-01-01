module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Aperture
import Mathlib.Tactic.Linarith

/-! Choose one scale for both the first inward shell and the remaining bounded part of the letter cell. At this scale even the smallest permitted radius clears the full observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Network Network.Flow MeasureTheory Set Filter
open Flow.Slot (Mass point scale Room)
open Placement (Layout)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v γ : ℝ} {η : Wide} {k : ℕ}
    {S : Set (Point 2)}

def base (F : Network.Flow.Frame κ) (v : ℝ) := shell F.ratio.val (v/2) 0

def rest (F : Network.Flow.Frame κ) (v : ℝ) :=
  cube v ∩ {y | edge F.ratio.val (v/2) 1 < radius y}

structure Ring (F : Network.Flow.Frame κ) (v : ℝ) (S : Set (Point 2)) : Prop where
  inside : S ⊆ cube v
  lower : ∀ y ∈ S, edge F.ratio.val (v/2) 1 < radius y
  measurable : MeasurableSet S

structure Aperture (F : Network.Flow.Frame κ) (q v u : ℝ) (k : ℕ) : Prop where
  positive : 0 < q
  inner : q < v
  outer : v < u
  upper : u < 1/2
  small : (scale F k).val < u - v
  gap : 4 * (scale F k).val < edge F.ratio.val (v/2) 1

theorem base_ring (F : Network.Flow.Frame κ) (hv : 0 < v) : Ring F v (base F v) := by
  refine ⟨fun y hy => mem_cube.mpr ?_,fun _ hy => hy.1,measurable_annulus _ _⟩
  have he := hy.2
  change radius y ≤ edge _ _ 0 at he
  rw [edge,pow_zero,inv_one,one_mul] at he
  exact (norm_le_radius y).trans_lt (he.trans_lt (half_lt_self hv))

theorem rest_ring (F : Network.Flow.Frame κ) (v : ℝ) : Ring F v (rest F v) := by
  have hc : Continuous (fun z : Point 2 => radius z) := by unfold radius; fun_prop
  exact ⟨inter_subset_left,fun _ hy => hy.2,
    measurableSet_ball.inter (measurableSet_lt measurable_const hc.measurable)⟩

theorem choose (F : Network.Flow.Frame κ) (hp : 0 < q) (hq : q < v) (hv : v < u)
    (hu : u < 1/2) : ∃ k, Aperture F q v u k := by
  have ht : Tendsto (fun j => (scale F j).val) atTop (𝓝 0) := by
    simp_rw [Flow.Slot.scale_val]
    exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ F.period_gt F.long_pos)).inv_tendsto_atTop
  have he := edge_pos F.ratio.property (half_pos (hp.trans hq)) 1
  obtain ⟨k,h₁,h₂⟩ := ((ht.eventually (gt_mem_nhds (sub_pos.mpr hv))).and
    ((ht.const_mul 4).eventually (gt_mem_nhds (by rw [mul_zero]; exact he)))).exists
  exact ⟨k,hp,hq,hv,hu,h₁,h₂⟩

namespace Aperture

variable (h : Aperture F q v u k)

theorem small_unit (r : Room F u η γ) : (scale F 1).val < u := by
  rw [Flow.Slot.scale_val,pow_one]
  refine lt_of_lt_of_le ?_ r.lower
  rw [inv_eq_one_div,div_lt_div_iff₀ F.ratio.property (by norm_num)]
  nlinarith only [r.fit.ratio,r.fit.protect]

def center (F : Network.Flow.Frame κ) (u : ℝ) (k : ℕ) (hu : 0 < u) : Layout F u u 1 where
  center _ := 0
  scale _ := scale F k
  small _ := Flow.Slot.scale_le_one _ _
  period _ := ⟨_,Flow.Slot.scale_lattice _ _⟩
  inside _ := by
    rw [norm_zero,zero_add]
    exact mul_le_of_le_one_left hu.le (Flow.Slot.scale_le_one _ _)
  apart i j he := (he (Subsingleton.elim i j)).elim

include h

theorem ordered : q < u := h.inner.trans h.outer

theorem short : (scale F k).val*q ≤ (scale F k).val :=
  mul_le_of_le_one_right (scale F k).property.le (by linarith only [h.ordered,h.upper])

theorem adjacent (hs : Ring F v S) (y : S) :
    (scale F k).val + (scale F k).val*q ≤ ‖y.val‖ := by
  linarith only [h.short,h.gap,hs.lower y.val y.property,radius_le_norm y.val]

theorem gap_window (hs : Ring F v S) :
    Gap (center F u k (h.positive.trans h.ordered)) q S (scale F k) := by
  refine ⟨h.ordered.le,Flow.Slot.scale_le_one _ _,⟨_,Flow.Slot.scale_lattice _ _⟩,
    fun y hy => ?_,fun y hy i => ?_,hs.measurable,
    (measure_mono hs.inside).trans_lt measure_ball_lt_top⟩
  · linarith only [h.short,h.small,mem_cube.mp (hs.inside hy)]
  change (scale F k).val*q + (scale F k).val*q ≤ ‖y-0‖
  rw [sub_zero]
  exact (add_le_add h.short le_rfl).trans (h.adjacent hs ⟨y,hy⟩)

theorem clearance (hs : Ring F v S) : Seed.Clearance (h.gap_window hs).window := by
  constructor
  · intro y
    change ‖y.val‖ + (scale F k).val < u
    linarith only [h.small,mem_cube.mp (hs.inside y.property)]
  intro y i hi
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    change (scale F k).val + (scale F k).val*q ≤ ‖y.val-0‖
    rw [sub_zero]
    exact h.adjacent hs y

end Aperture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
