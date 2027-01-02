module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Band

/-! The entire new endpoint cluster costs only a fixed charge per endpoint below the common center scale. The location of a closer auxiliary center never increases this charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space area)
open Spherical.Pressure.Convolution (inventory entry)
open MeasureTheory Metric
open scoped Classical ENNReal Topology

variable {g v : Graph} {d r : ℝ} {y z : Space}
set_option maxHeartbeats 900000

open Seed.Cap.Occupied.History (Cloud)
variable {a b : Cloud} {s : ℝ}
open Network.Volume (unitVolume)
open Spherical.Projection.Registration (position pool_initial pool_point)
open Spherical.Projection.Registration.Patch (pair)

theorem cloud_cover (a b : Cloud) (g v : Graph) (d : ℝ) :
    ((Cloud.actual (Registration.Patch.union g v)).add a).cost d ≤
      ((((Cloud.actual g).add a).add b).add (Cloud.actual v)).cost d := by
  refine Cloud.dominate _ _ ?_ _
  rintro (l|l)
  · obtain ⟨⟨t,l⟩,rfl⟩ := (position (pair g v)).surjective l
    have hp := pool_point (pair g v) t l
    have hs := pool_initial (pair g v) t l
    cases t
    · exact ⟨.inl (.inl (.inl l)),hp.symm,hs.symm.le⟩
    exact ⟨.inr l,hp.symm,hs.symm.le⟩
  exact (((a.member l).second (Cloud.actual g)).first b).first _

theorem charge_ends {δ : ℝ} (a : Cloud) (hs : 0 < s) (hr : 0 < r) (hr₀ : r ≤ s)
    (hd : d ≤ 1) (hs₀ : 4*s ≤ d) (hδ : 0 < δ) (hδ₀ : δ ≤ 4)
    (hn : ∀ i, dist (v.point i) y ≤ 4*s) (hc : ∀ i, δ*s ≤ v.initialScale i) :
    ((a.add (Cloud.root y hr)).add (Cloud.actual v)).cost d ≤
      (a.add (Cloud.root y hr)).cost d +
        v.word.1 * (16*unitVolume) * (Real.log (4/δ) + 3) := by
  let b := a.add (Cloud.root y hr)
  have he : r ≤ 4*s := hr₀.trans (le_mul_of_one_le_left hs.le (by norm_num))
  have hh := Atlas.Gap.append (p := b.point) (q := v.point) (c := v.initialScale)
    b.pos (.inr ()) he v.norm_point hn (mul_pos hδ hs) hc
    (mul_le_mul_of_nonneg_right hδ₀ hs.le) hs₀ hd
  rw [Fintype.card_fin,mul_div_mul_right _ _ hs.ne'] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
