module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Argument

/-! Products, tilted means and the two connected insertions on the
same fixed real lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile (amp codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff BoundedContinuousFunction

namespace Response

open Selection.Network.Table (Label)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame} {X Y : E → Observable}

open Equator.Quiet.Profile.Insertion (cut_smooth)
open scoped Classical

variable {f g : E → Point 2 → ℝ}

open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Insertion (point_bounded)
open Equator.Quiet.Profile.Insertion (cut_compact)

variable {W : Point 2 → ℝ}
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hW : Continuous W) (hk : HasCompactSupport W)
    (h : Family f)

include hν hρ hA hW hk h

theorem inserted (u : ℝ) (z : Site) :
    Smooth (fun e => F.insert u z (F.source W (f e)) (f e)) := by
  have hs := source hν hW h
  have ht : Continuous (fun y => cut u (y - F.position z)) :=
    (cut_smooth u).continuous.comp (continuous_id.sub continuous_const)
  have hm : Smooth (fun e => F.field (F.removed u z (F.source W (f e)))) :=
    (hs.mul (Family.constant ht)).field hρ hk (fun e y hy => by
      rw [Pi.mul_apply,Frame.source,image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul])
  have hc : ContDiff ℝ ∞ (fun e => F.correction u z (f e)) :=
    contDiff_const.sub (contDiff_const.sub ((Variation.optical_smooth hν).comp
      (contDiff_const.add (h.single (F.position z)))))
  exact ((Smooth.constant (hA.translate z)).mul hm.neg.exp).sub
    ((Smooth.constant (point_bounded hρ _)).smul (hc.mul (hs.single _)))

theorem paired (u v : ℝ) (z : Site) :
    ContDiff ℝ ∞ (fun e => F.pair u v z (F.source W (f e)) (f e)) := by
  have ha := inserted hν hρ hA hW hk h u 0
  have hb := inserted hν hρ hA hW hk h v z
  have hw := weighted hν hρ hW hk h
  exact ((ha.mul hb).tilted hw).sub ((ha.tilted hw).mul (hb.tilted hw))

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
