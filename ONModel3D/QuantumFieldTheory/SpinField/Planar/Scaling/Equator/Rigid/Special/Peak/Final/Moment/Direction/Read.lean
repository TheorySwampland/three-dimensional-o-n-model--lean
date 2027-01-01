module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Identity
import Mathlib.Tactic.Ring

/-! Separate the affine variation of the field from endpoint changes at fixed field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

def derivative (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (g : Point 2 → ℝ) :=
  ∑ z ∈ box (F.extent w.L), J z * coefficient F w.a w.L i z *
    deriv (vary F a w.u w.v z f g ω) 0

def endpoint (F : Frame) (w : Window) (a : ℝ) (f ω b : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) :=
  ∑ z ∈ box (F.extent w.L), J z * coefficient F w.a w.L i z *
    ((Source.Insertion.drift F.ν (F.t+ω 0)/a*f 0*b 0) * cov F f (F.point 0) (Source.Cloud.leg F a w.v z f ω) +
      (Source.Insertion.drift F.ν (F.t+ω (F.position z))/a*f (F.position z)*b (F.position z)) *
        cov F f (Source.Cloud.leg F a w.u 0 f ω) (F.point (F.position z)))

theorem unpack (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A)
    (hW : Continuous (Equator.Quiet.Profile.Insertion.cut w.f))
    (hK : HasCompactSupport (Equator.Quiet.Profile.Insertion.cut w.f))
    (ho : Continuous ω) (hb : Continuous b) (J : Site → ℝ) (i : Fin 3) (a : ℝ) :
    let f := F.source (Equator.Quiet.Profile.Insertion.cut w.f) ω
    readWeighted F w ω b J i / a^2 =
      derivative F w a f ω J i (driveTest F f ω b) - endpoint F w a f ω b J i := by
  intro f
  rw [readWeighted,derivative,endpoint,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_div_assoc,Source.Expansion.identity hν hρ hA hW hK ho hb]
  unfold f
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
