module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Split the covariance into the inner product already summed and a remainder integrable about the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


def scale (D d H β : ℝ) := H*D^(β/4)*d^(β/4)

def rest (F : Frame) (W : Window) (f ω : Point 2 → ℝ) (z : Site) (r : ℝ) :=
  F.pair W.u W.v z f ω - vacuum F z -
    (if ‖F.position z‖ ≤ r then Sparse.rawPair F W f ω z else 0)

structure Premise (F : Frame) (W : Window) (f ω : Point 2 → ℝ) (c : Point 2)
    (z : Site) (a H X t δ ε : ℝ) : Prop where
  start : 1 ≤ X
  size : 1 ≤ t
  band : δ ∈ Ioc (0:ℝ) (1/2)
  value : |F.one W.u 0 f ω| ≤ X*a*H*(depth c)^(-4-δ)
  finish : |F.one W.v z f ω| ≤ X*a*H*(depth (F.position z-c))^(-4-δ)
  direct : t*depth c ≤ ‖F.position z‖ →
    |F.pair W.u W.v z f ω - vacuum F z| ≤
      X*a^2*H^2*(depth c)^(-3+δ)*‖F.position z‖^(-4-8*δ)
  reverse : t*depth (F.position z-c) ≤ ‖F.position z‖ →
    |F.pair W.u W.v z f ω - vacuum F z| ≤
      X*a^2*H^2*(depth (F.position z-c))^(-3+δ)*‖F.position z‖^(-4-8*δ)

  central : depth c/(2*t) ≤ depth (F.position z-c) →
    depth c/(2*t) ≤ ‖F.position z‖ → ‖F.position z‖ ≤ t*depth c →
    |Sparse.rawPair F W f ω z| ≤ X*a^2*H^2*(depth c)^(-7-ε)

def gross (X t : ℝ) := 16*X + (X*t*(2*t)^4 + 2*X^2)

theorem gross_nonneg (hx : 1 ≤ X) (ht : 1 ≤ t) : 0 ≤ gross X t := by
  unfold gross; positivity

variable (e : Premise F W f ω c z a H X t δ ε)
include e

theorem mean (hb : β ≤ δ) :
    ‖F.position z‖ * |F.one W.u 0 f ω * F.one W.v z f ω| ≤
      scaled (2*X^2) a H (depth c) (depth (F.position z-c)) β :=
  means hb (depth_one _) (depth_one _) (split (F.position z) c) (norm_nonneg _) e.value e.finish

theorem outside (hb : β ≤ δ)
    (hr : t*depth c ≤ ‖F.position z‖ ∨ t*depth (F.position z-c) ≤ ‖F.position z‖) :
    ‖F.position z‖ * |F.pair W.u W.v z f ω - vacuum F z| ≤
      scaled (16*X) a H (depth c) (depth (F.position z-c)) β := by
  have hs := e.size
  have hz := first (F.position z) c
  have hy := second (F.position z) c
  have he : 0 ≤ X*a^2*H^2 := by have := e.start; positivity
  rcases hr with h|h

  · have hd := (le_mul_of_one_le_left (zero_le_one.trans (depth_one c)) hs).trans h
    exact (away e.band hb (depth_one c) (depth_one (F.position z-c)) hd (by linarith only [hz,hd])
      he (e.direct h)).trans_eq (by unfold scaled; rw [fee_comm]; ring)
  have hd := (le_mul_of_one_le_left (zero_le_one.trans (depth_one _)) hs).trans h
  exact (away e.band hb (depth_one (F.position z-c)) (depth_one c) hd (by linarith only [hy,hd])
    he (e.reverse h)).trans_eq (by unfold scaled; ring)

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
