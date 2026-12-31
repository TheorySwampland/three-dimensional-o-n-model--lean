module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Difference
import Mathlib.Tactic.Ring

/-! Determine the integrated leading term of a single endpoint
rise before taking the two-scale difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope

open Set Filter MeasureTheory Real
open Refined.Latitude (belt widths)
open Refined.Bow (pitch)
open Loop (patch Weight)
open scoped Topology

variable {B : ℕ} {η : ℝ × ℝ → ℝ} {f : ℝ → ℝ}

def lead (η : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (B : ℕ) (e : Bool) (j : ℕ) (z : ℝ × ℝ) :=
  -(2*π) / mesh e j * (η z * Bow.radial f (mesh e j) (depth B (mesh e j)) z)

theorem lead_eq (η : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (B : ℕ) (e : Bool) (j : ℕ) :
    lead η f B e j =
      fun z => -(2*π) / mesh e j * (moved η f (shift B e j) z - moved η f (-shift B e j) z) := by
  funext z
  simp only [lead,Bow.radial,shift,moved,Pi.neg_apply,sub_eq_add_neg]
  ring

theorem tested_eq (η : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (B : ℕ) (e : Bool) (j : ℕ) :
    tested η f B e j =
      fun z => -(2*π) / mesh e j * (fixed η f (-shift B e j) z - fixed η f (shift B e j) z) := by
  funext z
  unfold tested fixed
  ring

namespace Local

variable (h : Local f) (hw : Weight η) (hs : tsupport η ⊆ patch)
include h hw

theorem lead_integrable (B : ℕ) (e : Bool) (j : ℕ) : Integrable (lead η f B e j) := by
  rw [lead_eq]
  have hm := shift_measurable B e j
  exact ((h.moving hw hm).sub (h.moving hw hm.neg)).const_mul _

include hs

theorem lead_integral (B : ℕ) (e : Bool) (j : ℕ) :
    (∫ z, lead η f B e j z) = ∫ z, tested η f B e j z := by
  have hm := shift_measurable B e j
  rw [lead_eq,tested_eq,integral_const_mul,integral_const_mul,
    integral_sub (h.moving hw hm) (h.moving hw hm.neg),
    integral_sub (h.stationary hw hs hm.neg) (h.stationary hw hs hm),h.translate hw hs hm,
    h.translate hw hs hm.neg,neg_neg]

theorem lead_limit (hB : 0 < B) (e : Bool) :
    Tendsto (fun j => ∫ z, lead η f B e j z) atTop (𝓝 (∫ z, Dyadic.radial f η z)) := by
  obtain ⟨L,hL⟩ := hw.smooth.lipschitzWith_of_hasCompactSupport hw.compact one_ne_zero
  simp only [h.lead_integral hw hs]
  refine tendsto_integral_filter_of_dominated_convergence (F := tested η f B e)
    (major (4*π*L) f) ?_ ?_ (h.major_integrable _) (.of_forall (tested_limit hw hs f hB e))
  · refine .of_forall fun j => ?_
    rw [tested_eq]
    have hm := shift_measurable B e j
    exact (((h.stationary hw hs hm.neg).sub (h.stationary hw hs hm)).const_mul _).aestronglyMeasurable
  exact (tested_bound hL hs f B e).mono fun _ hj => .of_forall hj

end Local
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope
end
