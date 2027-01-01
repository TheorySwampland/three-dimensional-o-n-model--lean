module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Region

/-! Projected costs of the two insertions in either field. A change near the sensor may only edit an insertion near that sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical

structure Ends (F : Frame) (z : Site) (x : Point 2) (f g ω : Point 2 → ℝ)
    (u v a d U : ℝ) : Prop where
  left : Paid (F.region 0 d) (F.site f) (leg F a u 0 f ω) U
  right : Paid (F.region z d) (F.site f) (leg F a v z f ω) U
  left' : Paid (F.region 0 d) (F.site g) (leg F a u 0 g ω) U
  right' : Paid (F.region z d) (F.site g) (leg F a v z g ω) U
  point : Paid (F.region z d) (F.site f) (F.point (F.position z)) U
  fixed : 10 ≤ ‖x‖ → leg F a u 0 g ω = leg F a u 0 f ω
  fixed' : 10 ≤ dist (F.position z) x → leg F a v z g ω = leg F a v z f ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
