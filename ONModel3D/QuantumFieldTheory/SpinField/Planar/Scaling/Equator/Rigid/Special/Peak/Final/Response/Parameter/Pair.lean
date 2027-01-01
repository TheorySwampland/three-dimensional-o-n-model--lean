module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Bilinear
import Mathlib.Tactic.Ring

/-! The two scalar coefficients enter quadratically. -/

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

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}


theorem decompose (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (hb : b.2 = 0) (a : ℝ) (Ω : Point 2 → ℝ) (t : ℝ) (d : State w) (z : Site) :
    let U := input w (b + t • d)
    let P := Endpoint.pair F a w.u w.v z U Ω
    cov F U (leg F w a w.u 0 Ω (b + t • d)) (leg F w a w.v z Ω (b + t • d)) =
      F.pair w.u w.v z U Ω / a^2 - (t*slope F w d z) * P (false,true) -
      (t*slope F w d 0) * (P (true,false) - (t*slope F w d z) * P (true,true)) := by
  intro U P
  have hw := (weight hρ hf).bound (b+t • d)
  have h₁ := charge_bounded hρ hA hf (b+t • d) a w.u 0 Ω
  have h₂ := charge_bounded hρ hA hf (b+t • d) a w.v z Ω
  rw [opened hb,opened hb,Source.Cloud.pair_leg]
  exact Source.Cloud.cov_difference hw h₁ h₂
    ((point_bounded hρ (F.position 0)).smul _) ((point_bounded hρ (F.position z)).smul _) _ _

def multiplier (F : Frame) (w : Window) (J : Site → ℝ) (d : State w) (e : Mode)
    (z : Site) :=
  J z * (if e.1 then slope F w d 0 else 1) * (if e.2 then slope F w d z else 1)

def term (F : Frame) (w : Window) (a : ℝ) (Ω : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3)
    (b d : State w) (e : Mode) (t : ℝ) :=
  Endpoint.read F w a (affine (input w b) (input w d) t) Ω (multiplier F w J d e) i e

theorem along (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (hb : b.2 = 0) (a : ℝ) (Ω : Point 2 → ℝ) (t : ℝ) (d : State w) (J : Site → ℝ)
    (i : Fin 3) :
    let Q := fun e => term F w a Ω J i b d e t
    reader F w a Ω J i (b + t • d) =
      reading F w a (affine (input w b) (input w d) t) Ω J i -
        t * Q (false,true) - t * (Q (true,false) - t * Q (true,true)) := by
  intro Q
  simp only [Q,term,reader,reading,Endpoint.read,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [decompose hρ hA hf hb]
  simp only [linear,multiplier,ite_true,ite_false,Bool.false_eq_true]
  ring

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
