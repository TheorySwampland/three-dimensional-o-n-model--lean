module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Leg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each endpoint may be enlarged independently up to the common aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Source.Expansion (Family affine Series Line Schedule)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient)

namespace Endpoint

open Source.Expansion (Posted Leg post magnetic magnetic_pos)
open Equator.Quiet.Profile.Insertion (Pricing)

variable {F : Frame} {a B C H K l r d q x b u v w : ℝ} {z j : Site}
    {P : Pricing F.ν B} {S : Schedule F.ν B} {X : Family}
    {f g ω : Point 2 → ℝ}


open Source.Expansion (post_spin spin_le sensor_le sensorPrice)

theorem sensor_price (h : Line F S a l q x b u v z f 0 ω)
    (hj : j ∈ ({0,z} : Finset Site)) (hw : w ∈ Icc l b) (e : Bool) :
    Leg F S.P b j (sensor F a w j ω e) (cost S*l^(-(7:ℝ))) := by
  cases e
  · exact widen (h.original hj hw) h.ready.positive
  have hs : Posted F S.P b j (fun _ => F.point (F.position j))
      (sensorPrice F (S.P.L+1)) := ⟨_,hw.1.trans hw.2,h.ready,.sensor _⟩
  exact spin_leg h.ready (hw.1.trans hw.2) hs (sensor_le h.ready h.smooth)

theorem replace_price (h : Line F S a l q x b u v z f 0 ω)
    (hj : j ∈ ({0,z} : Finset Site)) (hw : w ∈ Icc l b) (hr : r ∈ Icc l b) (e : Bool) :
    Leg F S.P b j (replace F a w r j ω e) (cost S*r^(-(7:ℝ))) := by
  cases e
  · exact widen (h.modified hj hw hr) (h.ready.positive.trans_le hr.1)
  have ht := h.ready.extend hr.1 (by linarith only [h.range.2,hr.2])
  exact spin_leg ht hr.2 (post_spin ht hr.2 j) (spin_le ht)

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
