module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Reader

/-! The connected reader is smooth in the supremum norm of both inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}


variable (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hf : 0 < w.f)

include hρ hf in
theorem weight : Smooth (fun b => F.weight (input w b)) :=
  ((input_family w).field hρ (cut_compact hf) fun b y hy => by
    rw [input,image_eq_zero_of_notMem_tsupport hy,zero_mul]).exp

include hρ hA hf

theorem leg_smooth (a u : ℝ) (z : Site) (Ω : Point 2 → ℝ) :
    Smooth (leg F w a u z Ω) := by
  have hs := input_family w
  have ht : Continuous (fun y => cut u (y - F.position z)) :=
    (cut_smooth u).continuous.comp (continuous_id.sub continuous_const)
  have hm : Smooth (fun b => F.field (F.removed u z (input w b))) :=
    (hs.mul (Family.constant ht)).field hρ (cut_compact hf) (fun b y hy => by
      rw [Pi.mul_apply,input,image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul])
  have hu : Smooth (fun b => F.insert u z (input w b) Ω) :=
    ((Smooth.constant (hA.translate z)).mul hm.neg.exp).sub
      ((Smooth.constant (point_bounded hρ _)).smul (contDiff_const.mul (hs.single _)))
  have hv : ContDiff ℝ ∞ (fun b : State w => b.2 (pin w (F.position z))) :=
    ((pinned w).single _).comp contDiff_snd
  exact (hu.smul (contDiff_const (c := a⁻¹))).sub
    ((Smooth.constant (point_bounded hρ _)).smul (hv.mul (hs.single _)))

theorem smooth (a : ℝ) (Ω : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (reader F w a Ω J i) := by
  unfold reader
  refine ContDiff.sum (fun z _ => ?_)
  have ha := leg_smooth hρ hA hf a w.u 0 Ω
  have hb := leg_smooth hρ hA hf a w.v z Ω
  have hw := weight hρ hf
  exact contDiff_const.mul (((ha.mul hb).tilted hw).sub ((ha.tilted hw).mul (hb.tilted hw)))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
