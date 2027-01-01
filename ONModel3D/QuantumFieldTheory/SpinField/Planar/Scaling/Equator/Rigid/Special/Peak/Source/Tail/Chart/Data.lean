module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical inputs needed at both holes of the remote derivative.
Every local bound uses the same source and the same logarithmic field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

variable {v K : ℝ}

open NonGaussian Stress.Fixed
open Equator.Quiet.Profile (gain amp amp_pos amp_ratio gain_pos)
open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource cut_one cut_smooth cut_compact)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {G : Frame} {B L : ℝ}

open Equator.Quiet.Profile (codim)

structure ChartData (G : Frame) (W : Window) (M C r : ℝ) (l g : Point 2 → ℝ) : Prop where
  source : PositiveSource (G.source (cut W.f) l) C
  mass : G.mass (G.source (cut W.f) l) ≤ C
  decay : ∀ y, G.source (cut W.f) l y ≤ C * chartDecay y
  variation : ∀ y p, dist y p ≤ 1 →
    |G.source (cut W.f) l y - G.source (cut W.f) l p| ≤ C * chartDecay p * dist y p
  annular : Annular r C C g
  slope : ∀ T, |codim G.ν T| ≤ C
  window : ∀ y, ‖y‖ ≤ 4*W.L → |l y| ≤ M/2
  growth : ∀ y, 1 ≤ ‖y‖ → |l y| ≤ C + 3*log ‖y‖

variable {W : Window} {M r : ℝ} {l g : Point 2 → ℝ}

theorem ChartData.zero (h : ChartData G W M C r l g) (hy : ‖y‖ < r) :
    g y = 0 := h.annular.zero hy

theorem ChartData.remote (h : ChartData G W M C r l g)
    (hx : C+1 < ‖x‖) (hy : ‖y-x‖ ≤ 1) : g y = 0 := h.annular.remote hx hy

theorem ChartData.drive_le (h : ChartData G W M C r l g) (y : Point 2) :
    |codim G.ν (G.t+l y) * g y| ≤ C^2 := by
  rw [abs_mul,sq]
  exact mul_le_mul (h.slope _) (h.annular.price _) (abs_nonneg _)
    ((abs_nonneg _).trans (h.slope 0))

theorem ChartData.mono (h : ChartData G W M C r l g) (hc : C ≤ B) (hr : d ≤ r) :
    ChartData G W M B d l g := by
  refine ⟨⟨h.source.toCompactSource,fun y =>
    ⟨(h.source.range y).1,(h.source.range y).2.trans hc⟩⟩,h.mass.trans hc,
    fun y => (h.decay y).trans (mul_le_mul_of_nonneg_right hc (chartDecay_pos y).le),
    fun y p hp => (h.variation y p hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (chartDecay_pos p).le) dist_nonneg),
    ⟨fun y => (h.annular.price y).trans hc,fun y hy => ?_⟩,
    fun T => (h.slope T).trans hc,h.window,
    fun y hy => (h.growth y hy).trans (add_le_add hc le_rfl)⟩
  exact ⟨hr.trans (h.annular.support y hy).1,(h.annular.support y hy).2.trans hc⟩

theorem chart_mass {X : ℕ → Observable}
    (A : Mixed.Table u ν (Cloud.time F) X) (hs : Cloud.Setup u F ν X)
    (hf : Tendsto (fun i => (w i).f) u atTop) (hc : 1 ≤ C) :
    ∃ U ≥ (1:ℝ), ∀ᶠ i in u, ∀ f : Point 2 → ℝ, PositiveSource f C →
      (∀ p, f p ≤ C*chartDecay p) → (∀ p, 4*(w i).f ≤ ‖p‖ → f p = 0) →
      (F i).mass f ≤ U := by
  have hc' := zero_lt_one.trans_le hc
  obtain ⟨U,hU,hu⟩ := capSource_mass A hs (hf.const_mul_atTop (by norm_num : (0:ℝ) < 4)) hc'
  refine ⟨U,hU,?_⟩
  filter_upwards [hu,hf.eventually_gt_atTop 0] with i hi hi' f h h₁ h₂
  refine hi f h.toCompactSource h.nonneg fun p => ?_
  rw [capSource]
  rcases le_total ‖p‖ (4*(w i).f) with he|he
  · rw [cut_one (by positivity) he,one_mul]
    exact (h₁ p).trans (mul_le_mul_of_nonneg_left (chartDecay_le _) hc'.le)
  rw [h₂ p he]
  exact mul_nonneg (cut_mem _ _).1 (mul_nonneg hc'.le (Decay.positive _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
