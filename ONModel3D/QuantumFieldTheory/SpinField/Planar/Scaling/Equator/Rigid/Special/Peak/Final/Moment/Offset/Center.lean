module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Offset.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Perturb.Link
import Mathlib.Tactic.Ring

/-! Read the two relevant marks as a source derivative and one endpoint correction. -/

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

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Offset

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


open Moment.Trial (Length SourceData Budget schedule)
open Source.Tail (Patch)
open Variation (Power)
open Moment.Endpoint (Mode)

theorem unmarked (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) :
    Endpoint.read F w a f ω J i (false,false) = reading F w a f ω J i := by
  unfold Endpoint.read reading
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Source.Cloud.pair_leg]
  rfl

theorem initial (hρ : 0 < F.ρ) (hf : CompactSource f) (e : Mode) :
    gap F w a f ω g J i v e 0 =
      Endpoint.read F (widen w v) a f ω J i e - Endpoint.read F w a f ω J i e := by
  have hp : 0 < F.mass f := Source.Insertion.mass_pos (Frame.covered_weight hρ hf)
  simp only [gap,partition,affine,zero_div,zero_smul,add_zero,
    div_self (pow_ne_zero 2 hp.ne'),mul_one]

theorem identity (hρ : 0 < F.ρ) (hf : CompactSource f) :
    (fun t => weighted F (widen w v) a f ω J i g t - weighted F w a f ω J i g t) =
      (fun t => gap F w a f ω g J i v (false,false) t -
        gap F w a f ω g J i v (false,false) 0 * partition F f g t) := by
  funext t
  rw [initial hρ hf]
  simp only [weighted,change,gap,unmarked]
  ring

theorem endpoint_eq (hρ : 0 < F.ρ) (hf : CompactSource f) (u : Point 2 → ℝ) :
    endpoint F (widen w v) a f ω u J i - endpoint F w a f ω u J i =
      (Source.Insertion.drift F.ν (F.t+ω 0)/a * u 0) * gap F w a f ω g J i v (true,false) 0 := by
  rw [initial hρ hf]
  simp only [endpoint,widen,Endpoint.read,← Finset.sum_sub_distrib,Finset.mul_sum]

  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Endpoint.pair,Endpoint.sensor,ite_true,Bool.false_eq_true,ite_false,
    Frame.position_zero,Source.Expansion.actual,Source.Cloud.cov_smul]
  ring

theorem derivative_center (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g) (hm : Series K (partition F f g)) :
    HasDerivAt (fun t => gap F w a f ω g J i v (false,false) t -
        gap F w a f ω g J i v (false,false) 0 * partition F f g t)
      ((derivative F (widen w v) a f ω J i g - derivative F w a f ω J i g)/2) 0 := by
  rw [← identity hρ hf,sub_div]
  exact (derivative_weighted hρ hA hf hg hm).sub (derivative_weighted hρ hA hf hg hm)

end Offset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
