module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Dilation.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pointwise comparison in one translated phase. The
scalar variation gives the derivative of the discrete sum and
a separate covariance with the remote cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Dilation

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (kernel kernel_smooth)
open Equator.Quiet.Profile (gain)
open Equator.Quiet.Profile.Transport.Ward (dilation dilation_value dilation_weight
  scalar variation variation_eq)
variable {L G : Point 2 → ℝ} {c y : Point 2} {h r : ℝ}

def cost (F : Frame) (w : Window) (h t s : ℝ) (c : Point 2) :=
  let f := Single.field F w t s c
  cov F f (F.field (edge F (Single.window w c) (Single.length t s c) c))
    (F.field (driveTest F f (Single.length t s c) (Pole.sensor h t c)))

def Away (w : Window) (h t : ℝ) (c : Point 2) :=
  ∀ y, fderiv ℝ (Single.window w c) y (c+y) ≠ 0 → Pole.sensor h t c y = 0

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f) (hs : 0 ≤ s)

theorem window (w : Window) (c : Point 2) : ContDiff ℝ 1 (Single.window w c) :=
  ((cut_smooth _).of_le (by simp)).comp (contDiff_id.add contDiff_const)

include hν hρ hw hs in
theorem remainder (h t : ℝ) (c : Point 2) :
    HasDerivAt (fun r : ℝ => F.mean
      (F.source (Single.window w c) (Single.length t s c+r • Pole.sensor h t c))
      (F.field (edge F (Single.window w c) (Single.length t s c) c)))
      (cost F w h t s c) 0 := by
  have he := data hν (window w c) (Phase.window hw c).2 (Phase.length t hs c) c
  have hv := source_curve hν (Phase.window hw c).1 (Phase.window hw c).2
    (Phase.length t hs c) (Phase.sensor h t c)
  have hh := mean_derivative hρ hv (Tangent.constant (field_bounded hρ he.1 he.2))
  have hz (f : Point 2 → ℝ) : F.mean f 0 = 0 := by
    simpa using mean_smul F f 0 (0 : Observable)
  simpa only [zero_smul,add_zero,hz,zero_add] using! hh

include hν hρ hA hw hs in
theorem plain (he : Away w h t c) :
    HasDerivAt
      (Variation.plain F w (Single.window w c) (Single.length t s c) (Pole.sensor h t c) c)
      (rate F w h t s c - cost F w h t s c - Phase.rate F w h t s c) 0 := by
  have hv := ((switched hν hρ hw hs h t c).sub (remainder hν hρ hw hs h t c)).sub
    (Phase.derivative hν hρ hA hw h t hs c)
  refine hv.congr_of_eventuallyEq (.of_forall fun r => ?_)
  have hl : ContDiff ℝ 1 (Single.length t s c + r • Pole.sensor h t c) :=
    (length_smooth t hs c).add (contDiff_const.smul (sensor_smooth h t c))
  simp only [Variation.plain,Pi.sub_apply,perturbed,Phase.total,
    split hν hρ (window w c) (Phase.window hw c).2 hl c,fixed he F r]

include hν hρ hA hw hs in
theorem estimate {B D E M ε J : ℝ}
    (he : Away w h t c) (hd : Variation.Estimate F w B D E M ε)
    (hv : Variation.Data F B D E M (Single.window w c) (Single.length t s c) (Pole.sensor h t c))
    (hc : ‖c‖ ≤ D) (hh : |cost F w h t s c| ≤ J) :
    |rate F w h t s c - Phase.rate F w h t s c| ≤ ε + J := by
  obtain ⟨v,h₁,h₂⟩ := hd.plain _ _ _ hv c hc
  rw [h₁.unique (plain hν hρ hA hw hs he)] at h₂
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp h₂).1,(abs_le.mp hh).1],
    by linarith only [(abs_le.mp h₂).2,(abs_le.mp hh).2]⟩)

end Dilation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
