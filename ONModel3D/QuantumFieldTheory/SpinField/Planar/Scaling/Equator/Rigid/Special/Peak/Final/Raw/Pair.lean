module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Pricing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pair a localized operator family against the actual probe.
Integration and the finite coordinate sum commute on the unit box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Critical NonGaussian Stress.Fixed
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped BoundedContinuousFunction ContDiff

variable {F : Frame} {w : Window} {P : Tile} {L : ℝ} {q : Point 2}
    {W : Point 2 → ℝ} {ε : ℝ}

def reading (F : Frame) (w : Window) (t s u ε h : ℝ) (W : Point 2 → ℝ) (x : Point 2) :=
  W x * (exp (6*t) * J s x u ^ 6 * probeFactor t s x u) *
    Source.Lattice.moment F w t s ε h x u

theorem reading_outer (F : Frame) (w : Window) (t s u ε h n : ℝ) (x : Point 2) :
    reading F w t s u ε h (fun y => Source.Cap.window n (atPoint s y)) x =
      Source.Lattice.outer t s n x u * Source.Lattice.moment F w t s ε h x u := rfl

namespace Tile

abbrev Family := Fin 3 → Point 2 → (Point 2 →ᵇ ℝ) →L[ℝ] ℝ

structure Reader (P : Tile) (F : Frame) (w : Window) (ε : ℝ)
    (W : Point 2 → ℝ) (R : Family) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (R i)
  value : ∀ i x g, R i x g = P.amplitude W i x * P.observe F w ε i x g

def Clear (P : Tile) (W : Point 2 → ℝ) :=
  ∀ x : Point 2, ‖x‖ ≤ 1/8 → W (P.source x) ≠ 0 →
    P.h ≤ ‖atPoint P.s (P.source x)‖

namespace Reader

variable {R : Family} (r : P.Reader F w ε W R)
include r

theorem supported (i : Fin 3) (hx : 1/8 ≤ ‖x‖) : R i x = 0 := by
  ext g
  rw [r.value,amplitude_zero W i hx,zero_mul]
  rfl

theorem integrable_pair (e : Regular P B L q) (i : Fin 3) :
    Integrable (fun x => R i x (e.vector x)) := by
  apply ((r.smooth i).continuous.clm_apply e.vector_continuous).integrable_of_hasCompactSupport
  exact HasCompactSupport.intro (isCompact_closedBall (0:Point 2) 1) fun y hy => by
    rw [e.vector_zero (le_of_not_ge (by
      simpa only [mem_closedBall,dist_zero_right] using hy)),map_zero]

theorem pair (e : Regular P B L q) (h : Clear P W) (x : Point 2) :
    cut (1/32) x * reading F w P.t P.s P.u ε P.h W (P.source x) =
      ∑ i, R i x (e.vector x) := by
  by_cases hx : 1/8 ≤ ‖x‖
  · simp only [r.supported _ hx,_root_.zero_apply,Finset.sum_const_zero,
      cut_zero (by norm_num : (0:ℝ) < 1/32) (by linarith only [hx] : 4*(1/32:ℝ) ≤ ‖x‖),zero_mul]
  by_cases hw : W (P.source x) = 0
  · simp only [r.value,amplitude,reading,hw,mul_zero,zero_mul,Finset.sum_const_zero]
  have hk := h x (le_of_not_ge hx) hw
  rw [reading,coordinate]
  simp only [Finset.mul_sum,r.value]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = _ * P.observe F w ε i x (P.kernel x)
  rw [observe_kernel e hk,cut_one (by norm_num : (0:ℝ) < 1/4)
    (by linarith only [lt_of_not_ge hx] : ‖x‖ ≤ 1/4),amplitude]
  ring

theorem integral (e : Regular P B L q) (h : Clear P W) :
    (∫ x, cut (1/32) x * reading F w P.t P.s P.u ε P.h W (P.source x)) =
      ∑ i, ∫ x, R i x (e.vector x) := by
  simp only [r.pair e h]
  exact integral_finsetSum _ fun i _ => r.integrable_pair e i

end Reader

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
