module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Perturb.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluate the reference signal pair and its two magnetic corrections
at individual lattice sites. -/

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


theorem linear (w : Window) (b d : State w) (t : ℝ) :
    input w (b + t • d) = affine (input w b) (input w d) t := by
  funext y
  change cut w.f y * (b.1 (pin w y) + t * d.1 (pin w y)) =
    cut w.f y * b.1 (pin w y) + t * (cut w.f y * d.1 (pin w y))
  ring

def slope (F : Frame) (w : Window) (d : State w) (z : Site) :=
  d.2 (pin w (F.position z))

theorem reference_leg (hb : b.2 = 0) :
    leg F w a u z Ω b = Source.Cloud.leg F a u z (input w b) Ω := by
  simp [leg,hb]

theorem start_read (hb : b.2 = 0) :
    reader F w a Ω J i b = reading F w a (input w b) Ω J i := by
  simp only [reader,reading,reference_leg hb,Source.Cloud.pair_leg]

theorem opened (hb : b.2 = 0) :
    leg F w a u z Ω (b + t • d) =
      Source.Cloud.leg F a u z (input w (b + t • d)) Ω -
        (t*slope F w d z) •
          (input w (b + t • d) (F.position z) • F.point (F.position z)) := by
  rw [leg,smul_smul,slope]
  simp [hb]

theorem charge_bounded (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (b : State w) (a u : ℝ) (z : Site) (Ω : Point 2 → ℝ) :
    IsBoundedObservable (Source.Cloud.leg F a u z (input w b) Ω) := by
  have hs := (leg_smooth hρ hA hf a u z Ω).bound (b.1,0)
  rw [reference_leg (show ((b.1,0) : State w).2 = 0 from rfl)] at hs
  exact hs

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
