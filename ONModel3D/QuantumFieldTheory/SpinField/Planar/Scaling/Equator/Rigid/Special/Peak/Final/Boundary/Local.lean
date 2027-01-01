module

import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Translation
import Mathlib.Tactic.Positivity

/-! Conditions on one finite chart and its two physical
derivatives. The width and the annular cutoff may be varied
after the source and outer scales have been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Boundary

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {E B J K D₀ E₀ M n : ℝ} {L a : Point 2 → ℝ} {p : Band.Chart}

structure Local (F : Frame) (w : Window) (M D₀ E₀ B K J₀ m n h G ε t s : ℝ) : Prop where
  constant : Optics.Constants F.ν B
  width : 0 < F.ρ
  bounded : IsBoundedObservable F.A
  kernel : Controlled K
  size : 1 ≤ K
  step : 1 ≤ J₀
  shift : ∀ u ∈ Icc (0:ℝ) 1, |deriv smoothTransition u| ≤ J₀
  duration : t ∈ Icc (0:ℝ) 1
  curvature : s ∈ Icc (exp (-n)) (exp n)
  deep : 1 ≤ n
  price : ∀ p : Band.Chart, p.n = n → p.Price (exp m)
  sensor : h ∈ Ioc (0:ℝ) (1/100)
  gap : h ≤ exp (-n)
  room : Room w B (exp m) D₀ E₀ M
  shell : Shell w (exp m)
  slope : cost K (exp m) h ≤ D₀
  estimate : Variation.Estimate F w (B^2) D₀ E₀ M ε
  residual : 0 ≤ ε
  control : 0 ≤ G
  outside : Separated F w s m G

variable {J₀ m G ε : ℝ}

namespace Local

variable (l : Local F w M D₀ E₀ B K J₀ m n h G ε t s)

def chart (hu : u ∈ Icc (0:ℝ) 1) : Band.Chart :=
  ⟨t,s,n,u,l.duration,l.curvature,l.deep,hu⟩

include l

theorem positive : 0 < s := (exp_pos _).trans_le l.curvature.1

theorem active (hx : Source.Cap.window n (atPoint s x) ≠ 0)
    (hu : u ∈ Icc (0:ℝ) 1) : Active (l.chart hu) (exp m) h x :=
  ⟨l.price _ rfl,hx,l.sensor,l.gap⟩

theorem path (hx : Source.Cap.window n (atPoint s x) ≠ 0) :
    |Carry.test F w t s h x 1 - Carry.test F w t s h x 0 - Spatial.carried F w t s h x| ≤
      Boundary.residual B (exp m) w.f G (cost K (exp m) h) ε := by
  have h₀ := l.active hx (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  refine Carry.integrate_error (Carry.raw_continuous l.constant.free l.width l.bounded
    l.shell.pos l.positive l.sensor.1 h₀.pole t) ?_
  exact fun _ hu => (l.active hx hu).estimate l.constant l.width l.bounded l.room
    l.shell l.size l.kernel l.slope l.residual l.control l.estimate l.outside

theorem difference (hx : Source.Cap.window n (atPoint s x) ≠ 0) :
    |Spatial.row F w t s h x 1 - Spatial.row F w t s h x 0 - Spatial.carried F w t s h x| ≤
      2*delay B (exp m) w.f G J₀ (cost K (exp m) h) +
      Boundary.residual B (exp m) w.f G (cost K (exp m) h) ε := by
  have he (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      |Spatial.row F w t s h x u - Carry.test F w t s h x u| ≤
        delay B (exp m) w.f G J₀ (cost K (exp m) h) :=
    (l.active hx hu).translation l.constant l.width l.bounded l.shell l.size l.kernel
      l.control l.outside l.step l.shift
  have hm (a b c d z : ℝ) : a-b-z = ((a-c)-(b-d))+(c-d-z) := by ring
  rw [hm _ _ (Carry.test F w t s h x 1) (Carry.test F w t s h x 0),two_mul]
  exact (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans
    (add_le_add (he 1 ⟨zero_le_one,le_rfl⟩) (he 0 ⟨le_rfl,zero_le_one⟩))) (l.path hx))

end Local

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
