module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Pointwise
import Mathlib.Tactic.Positivity

/-! A quantitative integrated exchange on one fixed
lattice chart. The three loss terms arise from the bulk,
the outer shell and the spatial approximation. -/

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

variable {J₀ m G ε A C : ℝ}

def full (B E R G J₀ J ε n C A h : ℝ) :=
  payment B E R G J₀ J ε * ((2*exp n)^3 * volume.real (Metric.closedBall (0:Point 2) 1)) +
    2*(Approx.loss C*A^7*√h)

def deviation (F : Frame) (w : Window) (t s n h : ℝ) :=
  (∫ x, Source.Cap.window n (atPoint s x) * Spatial.left F w t s x) -
    (∫ x, Source.Cap.window n (atPoint s x) * Seam.k F w (shiftTime t s x) s x) -
    ungated F w t s n h

namespace Local

variable (l : Local F w M D₀ E₀ B K J₀ m n h G ε t s)
include l

theorem ready (hg : Band.SingleControl F w s m G) (ha : exp m ≤ A)
    (hc : Band.price B G (exp m) ≤ A)
    (hl : 100*A^3*h ≤ 1) (hu : u ∈ Icc (0:ℝ) 1) :
    Spatial.ready F w A n t s h u :=
  Band.ready (l.price (l.chart hu) rfl) l.constant l.width l.bounded l.room.field
    l.control hg l.shell.hole ha hc l.sensor.1 hl

theorem exchange (hg : Band.SingleControl F w s m G)
    (ha : exp m ≤ A) (hp : Band.price B G (exp m) ≤ A)
    (hl : 100*A^3*h ≤ 1) (hc : 1 ≤ C) (hf : UniformForm C) :
    |deviation F w t s n h| ≤ full B (exp m) w.f G J₀ (cost K (exp m) h) ε n C A h := by
  let T := Metric.closedBall (0:Point 2) (2*exp n)
  have hk : IsCompact T := isCompact_closedBall _ _
  have he : Spatial.covers T n s := by
    intro x hx
    exact Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (l.chart (left_mem_Icc.mpr zero_le_one)).compact hx)
  have ht := Spatial.exchange l.positive hk he l.constant.free l.width l.bounded l.shell.pos
    (zero_le_one.trans l.deep) l.sensor.1 l.gap
    (l.ready hg ha hp hl ⟨le_rfl,zero_le_one⟩) (l.ready hg ha hp hl ⟨zero_le_one,le_rfl⟩)
    l.nonneg l.pointwise hc hf
  unfold T at ht
  rw [Measure.addHaar_real_closedBall' volume 0 (by positivity : 0 ≤ 2*exp n),
    show Module.finrank ℝ (Point 2) = 3 by simp [Point]] at ht
  exact ht

end Local

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
