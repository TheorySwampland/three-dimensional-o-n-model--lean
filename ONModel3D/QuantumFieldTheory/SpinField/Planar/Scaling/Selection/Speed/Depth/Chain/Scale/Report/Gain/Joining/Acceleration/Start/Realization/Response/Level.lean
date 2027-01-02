module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Domain

/-! The local insertion geometry supplies an integrable weight for both the finite bulk and the opposite marked cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt Proper)
open Filter MeasureTheory Finset
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Transfer.RealArc (column matrix sampled shrink)
open QFTInfra.Foundation (Point)
open Start.Contact (raw)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η : Wide}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {d : ℕ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QFTInfra.Foundation (radius)
open Start.Local (region cap radii)
open Network.Volume (Space)
open Transfer.Bulk (ball bound mass domain bound_one Size)
open Transfer (Pair)
open Transfer.Shell (Root)
open Start.Passage (edge edgeUnit)
open Seam.Opposite (density)
variable {r u b : ℝ} (hb : Size G u r b) (w : Flow.Family) (X : Finset Site)

include hb in
theorem body_level (F : Frame κ) (T : Tuning κ) (η : Wide) :
    IntegrableOn (fun y => body_mass G T b w y *
      F.diagram.level η (pad w (ball G T b w y))) (Start.Local.region r X) := by
  obtain ⟨l,hl,h⟩ := minimum hb w T
  obtain ⟨H,hH⟩ := body_region hb w X T
  have hm : IntegrableOn (body_mass G T b w) (Start.Local.region r X) := by
    refine (integrableOn_const (C := (l^3)⁻¹)
      (Start.Local.region_finite hb.spacing X)).mono'
      (body_measurable ..).aestronglyMeasurable (.of_forall fun y => ?_)
    by_cases hy : (w,y) ∈ domain G T
    · rw [body_mass,Set.indicator_of_mem hy,Transfer.Bulk.mass,
        Real.norm_of_nonneg (inv_pos.mpr (pow_pos (ball G T b w y).2.property _)).le]
      exact inv_anti₀ (pow_pos hl 3) (pow_le_pow_left₀ hl.le (h y) 3)
    rw [body_mass,Set.indicator_of_notMem hy,norm_zero]
    exact (inv_pos.mpr (pow_pos hl _)).le
  refine level_integrable (H := H) F η w
    ((Transfer.Bulk.measurable_ball G T b).comp (measurable_const.prodMk measurable_id)) hm hl ?_
  filter_upwards [ae_restrict_mem (Start.Local.region_measurable r X)] with y hy _
  exact ⟨(hH y hy).1,h y,(hH y hy).2⟩

theorem edge_level (F : Frame κ) (T : Tuning κ) (η : Wide) (p : Root) (q : Pair G) :
    Integrable (fun y => density G T q (p,y) *
      F.diagram.level η (pad (Seam.outer G q p) (edge G T (Seam.sphere G p) y))) := by
  let s := Seam.sphere G p
  let H := max (s.2.val + QFTInfra.Foundation.radius s.1) (edgeUnit G T s).val
  have he : Measurable (fun y => edge G T s y) := measurable_id.prodMk measurable_const
  refine level_integrable (H := H) F η _ he (Seam.Opposite.mass G T q p).1
    (edgeUnit G T s).property (.of_forall fun y hy => ?_)
  have hm : (p,y) ∈ Seam.Opposite.domain G T q :=
    Classical.byContradiction fun h => hy (Set.indicator_of_notMem h _)
  have h₁ : QFTInfra.Foundation.radius (y-s.1) < s.2.val := hm.1
  have h₂ := Current.Multiple.radius_triangle (y-s.1) s.1
  rw [sub_add_cancel] at h₂
  exact ⟨h₂.trans ((add_le_add h₁.le le_rfl).trans (le_max_left ..)),le_rfl,le_max_right ..⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
