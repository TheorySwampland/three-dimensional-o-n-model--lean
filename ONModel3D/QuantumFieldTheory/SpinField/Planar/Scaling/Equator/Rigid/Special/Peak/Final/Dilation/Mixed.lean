module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Dilation.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Length.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Cross.Switch
import Mathlib.Tactic.Ring

/-! The derivative of the central reading may be
calculated by perturbing the optical length first. The
perturbation moves with the physical test. -/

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

def value (F : Frame) (W L G : Point 2 → ℝ) :=
  let f := F.source W L
  F.mean f (F.field (driveTest F f L G))

def change (F : Frame) (W L G H V : Point 2 → ℝ) :=
  let f := F.source W L
  F.mean f (F.field (Length.second F f L H G V)) +
    cov F f (F.field (driveTest F f L G)) (F.field (driveTest F f L H))

theorem symmetric (F : Frame) (W L G H V : Point 2 → ℝ) :
    change F W L G H V = change F W L H G V := by
  unfold change
  dsimp only
  rw [Length.swap,cov_comm]

theorem derivative (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hW : Continuous W) (hk : HasCompactSupport W) {L G H V : ℝ → Point 2 → ℝ}
    (hl : Length.Path L H) (hg : Length.Path G V) (t : ℝ) :
    HasDerivAt (fun r => value F W (L r) (G r)) (change F W (L t) (G t) (H t) (V t)) t := by
  have hf := Cross.translated (hl.curve hν hW hk) t
  have hd := Cross.translated (hl.mixed hg hν hW hk) t
  have hh := mean_derivative hρ hf (hd.field hρ)
  rw [zero_add] at hh
  simpa only [Function.comp_def,sub_add_cancel,mul_one] using!
    hh.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm

def rate (F : Frame) (w : Window) (h t s : ℝ) (c : Point 2) :=
  let L := Single.length t s c
  let G := Pole.sensor h t c
  change F (Single.window w c) L G (slope c L) (speed c G)

def perturbed (F : Frame) (w : Window) (h t s : ℝ) (c : Point 2) (r : ℝ) :=
  let L := Single.length t s c + r • Pole.sensor h t c
  value F (Single.window w c) L (slope c L)

private theorem mixed {L G : Point 2 → ℝ} (c : Point 2)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hW : Continuous W) (hk : HasCompactSupport W)
    (hl : Differentiable ℝ L) (hg : Differentiable ℝ G)
    (h₁ : Continuous (slope c L)) (h₂ : Continuous (speed c G)) :
    HasDerivAt (fun r : ℝ => value F W (L+r • G) (slope c (L+r • G)))
      (change F W L G (slope c L) (speed c G)) 0 := by
  have hd := derivative hν hρ hW hk (Length.straight hl.continuous hg.continuous)
    (Length.straight h₁ h₂) 0
  simp only [zero_smul,add_zero] at hd
  simp only [slope_add hl hg]
  rw [symmetric]
  exact hd

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hw : 0 < w.f) (hs : 0 ≤ s)
include hν hρ hw hs

theorem reading (h t : ℝ) (c : Point 2) :
    HasDerivAt (fun u => Pole.reading F w h u s c) (-(rate F w h t s c)) t :=
  (derivative hν hρ (Phase.window hw c).1 (Phase.window hw c).2
    (optical hs c) (test h c) t).neg

omit hν hρ hw in
private theorem slope_continuous (t : ℝ) (c : Point 2) :
    Continuous (slope c (Single.length t s c)) :=
  (optical hs c).slope.comp ((continuous_const (y := t)).prodMk continuous_id)

omit hν hρ hw hs in
private theorem speed_continuous (h t : ℝ) (c : Point 2) :
    Continuous (speed c (Pole.sensor h t c)) :=
  ((sensor_smooth h t c).continuous_fderiv (by simp) |>.clm_apply
    (continuous_const.add continuous_id)).neg

theorem switched (h t : ℝ) (c : Point 2) :
    HasDerivAt (perturbed F w h t s c) (rate F w h t s c) 0 := by
  have hd := mixed (L := Single.length t s c) (G := Pole.sensor h t c)
    c hν hρ (Phase.window hw c).1 (Phase.window hw c).2
    ((length_smooth t hs c).differentiable (by simp))
    ((sensor_smooth h t c).differentiable (by simp))
    (slope_continuous hs t c) (speed_continuous h t c)
  unfold rate perturbed
  exact hd

end Dilation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
