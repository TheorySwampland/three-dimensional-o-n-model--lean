module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Read the connected pair at a fixed reference length. On either
side the change of drift enters linearly. -/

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


def leg (F : Frame) (w : Window) (a u : ℝ) (z : Site) (Ω : Point 2 → ℝ)
    (b : State w) : Observable :=
  Source.Cloud.leg F a u z (input w b) Ω -
    (b.2 (pin w (F.position z)) * input w b (F.position z)) • F.point (F.position z)

def reader (F : Frame) (w : Window) (a : ℝ) (Ω : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3)
    (b : State w) :=
  ∑ z ∈ box (F.extent w.L), J z * coefficient F w.a w.L i z *
    cov F (input w b) (leg F w a w.u 0 Ω b) (leg F w a w.v z Ω b)

def start (F : Frame) (w : Window) (Ω : Point 2 → ℝ) (hΩ : Continuous Ω)
    (hν : IsFreeBoundaryState betaChi F.ν) : State w :=
  (⟨fun y => gain F.ν F.t (exp (Ω y.val)),
    (Response.source (E := ℝ) hν (W := fun _ => 1) continuous_const
      (Family.constant hΩ)).spatial 0 |>.comp continuous_subtypeVal |>.congr
      (fun y => by simp [Frame.source])⟩,0)

theorem input_start (F : Frame) (w : Window) (Ω : Point 2 → ℝ) (hΩ : Continuous Ω)
    (hν : IsFreeBoundaryState betaChi F.ν) (hf : 0 < w.f) (he : w.f ≤ w.L) :
    input w (start F w Ω hΩ hν) = F.source (cut w.f) Ω := by
  funext y
  change cut w.f y * gain F.ν F.t (exp (Ω (pin w y).val)) =
    cut w.f y * gain F.ν F.t (exp (Ω y))
  rcases le_total ‖y‖ (4*w.f) with hy|hy
  · rw [pin_mem (hy.trans ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_max_right ..)))]
  rw [cut_zero hf hy,zero_mul,zero_mul]

theorem leg_eq {b : State w} {U : Point 2 → ℝ}
    (h : b.2 (pin w (F.position z)) =
      (codim F.ν (F.t + U (F.position z)) - codim F.ν (F.t + Ω (F.position z))) / a) :
    leg F w a u z Ω b = Source.Cloud.leg F a u z (input w b) U := by
  funext σ
  simp only [leg,Source.Cloud.leg,Frame.insert,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h,
    Frame.correction,div_eq_mul_inv]
  ring

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
