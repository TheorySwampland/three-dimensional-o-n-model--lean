module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Unary

/-! Compress one finite support into a common slot without changing its internal positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}
open Filter
open scoped Topology

variable {a : ℕ} (h : Room F u η γ)
    (ha : ∀ z ∈ X, (scale F a).val * (‖r • embed z‖ + v) ≤ u)

include h in
theorem fits (X : Finset Site) (r v : ℝ) :
    ∃ a, ∀ z ∈ X, (scale F a).val * (‖r • embed z‖ + v) ≤ u := by
  have ht : Tendsto (fun a => (scale F a).val) atTop (𝓝 0) := by
    have hl : 1 < F.ratio.val := by nlinarith only [h.fit.protect,h.fit.ratio]
    simpa only [Slot.scale_val,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr F.ratio.property.le) (inv_lt_one_of_one_lt₀ hl)
  refine Eventually.exists (f := atTop) ((eventually_all_finset X).mpr fun z _ => ?_)
  have he := ht.mul_const (‖r • embed z‖ + v)
  rw [zero_mul] at he
  exact he.eventually_le_const ((by norm_num : (0:ℝ) < 1/3).trans_le h.lower)

def capsule (ha : ∀ z ∈ X, (scale F a).val * (‖r • embed z‖ + v) ≤ u) :
    Layout F v u r r (fun _ : Fin 1 => X) {0} where
  center _ := 0
  scale _ := Slot.scale F a
  small _ := Slot.scale_le_one F a
  period _ := ⟨_,Slot.scale_lattice F a⟩
  inside _ z hz := by
    refine ⟨0,mem_singleton_self _,?_⟩
    simp only [add_zero,map_zero,smul_zero,sub_zero,norm_smul_of_nonneg
      (Slot.scale F a).property.le,← mul_add]
    exact ha z hz
  apart i j hij := (hij (Subsingleton.elim _ _)).elim

variable (hv : v < 1/2)

def compress : Space F v r X →L[ℝ] Mass F u :=
  (Support.toSlot r).comp (((capsule ha).product η h.fit.one hv).toContinuousLinearMap 0 0)

theorem compressed (w : Fiber F v r X) :
    compress h ha hv (Support.point η w) =
      Slot.point η (Support.slot ((capsule ha).assemble (fun _ => w))) := by
  have he : Function.update (0 : Fin 1 → Space F v r X) 0 (Support.point η w) =
      fun _ => Support.point η w := by
    funext i
    rw [Subsingleton.elim i 0,Function.update_self]
  rw [compress,ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply,he]
  have hu := (capsule ha).product_point η h.fit.one hv (fun _ => w)
  rw [hu]
  exact Support.origin_point η _

theorem tested_compress {T : Mass F u →L[ℝ] ℝ} (ht : Tested T) :
    Tested (T.comp (compress h ha hv)) := by
  have h₁ := Turn.tested_reindex (Support.slot (F := F) (u := u) (r := r))
    Support.measurable_slot ht
  exact Turn.tested_slot (capsule ha) η h.fit.one hv h₁ 0 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
