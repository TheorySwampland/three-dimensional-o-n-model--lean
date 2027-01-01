module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Vector
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three coordinate components of the actual gated probe.
Linearity under rescaling a variation holds even before we prove
any differentiability of the spatial family. -/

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

theorem scale_response (F : Frame) (w : Window) (z : Site)
    (a g : Point 2 → ℝ) (d : ℝ) :
    F.response w.u w.v z (cut w.f) a (d • g) =
      d * F.response w.u w.v z (cut w.f) a g := by
  let f (r : ℝ) := F.pair w.u w.v z (F.source (cut w.f) (a + r • g)) (a + r • g)
  have he (r : ℝ) : r • d • g = (d*r) • g := by rw [smul_smul,mul_comm]
  simp only [Frame.response, he]
  simpa only [mul_zero,smul_eq_mul] using deriv_comp_mul_left d f 0

def gateAt (F : Frame) (t s u ε : ℝ) (x : Point 2) (z : Site) :=
  movingGate s ε (lengthLog t s x u) (F.position z)

def driveAt (F : Frame) (w : Window) (t s u ε h : ℝ) (x : Point 2) (i : Fin 3) :=
  Moment.readWeighted F w (lengthLog t s x u) (Source.Lattice.direction t s h x u)
    (gateAt F t s u ε x) i

theorem coordinate (F : Frame) (w : Window) (t s u ε h : ℝ) (x : Point 2) :
    Source.Lattice.moment F w t s ε h x u =
      ∑ i, 2 * b t s x i * driveAt F w t s u ε h x i := by
  simp only [Source.Lattice.moment,driveAt,Moment.readWeighted,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Source.Lattice.entry,Source.Lattice.coefficient,dotProduct,Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Source.Insertion.coefficient Source.Lattice.drive gateAt
  ring

namespace Tile

def amplitude (P : Tile) (W : Point 2 → ℝ) (i : Fin 3) (x : Point 2) :=
  cut (1/32) x * W (P.source x) *
    (exp (6*P.t) * J P.s (P.source x) P.u ^ 6 * (2*b P.t P.s (P.source x) i))

def observe (P : Tile) (F : Frame) (w : Window) (ε : ℝ) (i : Fin 3)
    (x : Point 2) (g : Point 2 → ℝ) :=
  Moment.readWeighted F w (lengthLog P.t P.s (P.source x) P.u) g
    (gateAt F P.t P.s P.u ε (P.source x)) i

theorem amplitude_zero (W : Point 2 → ℝ) (i : Fin 3) (hx : 1/8 ≤ ‖x‖) :
    P.amplitude W i x = 0 := by
  rw [amplitude,cut_zero (by norm_num : (0:ℝ)<1/32) (by linarith only [hx]),zero_mul,zero_mul]

theorem observe_kernel (e : P.Regular B L q) (hx : P.h ≤ ‖atPoint P.s (P.source x)‖)
    (F : Frame) (w : Window) (ε : ℝ) (i : Fin 3) :
    P.observe F w ε i x (P.kernel x) =
      (cut (1/4) x * probeFactor P.t P.s (P.source x) P.u) *
        driveAt F w P.t P.s P.u ε P.h (P.source x) i := by
  let d := cut (1/4) x * probeFactor P.t P.s (P.source x) P.u
  have he : P.kernel x = d • Source.Lattice.direction P.t P.s P.h (P.source x) P.u := by
    funext y
    rw [e.kernel_eq hx,Pi.smul_apply,smul_eq_mul,← mul_assoc]
  simp only [observe,driveAt,he,Moment.readWeighted,scale_response,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold d
  ring

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
