module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Perturb.Value
import Mathlib.Tactic.Ring

/-! Identify the derivative of the centered numerator without estimating the derivative of the partition function. -/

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

variable (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g)
include hρ hA hf hg

theorem derivative_reading :
    HasDerivAt (fun t => reading F w a (affine f g t) ω J i)
      (derivative F w a f ω J i g) 0 := by
  simp only [reading_at,derivative]
  refine HasDerivAt.fun_sum fun z _ => HasDerivAt.const_mul _ ?_
  have hh := (Source.Expansion.affine_covariance hρ hf hg
    (Source.Expansion.leg_path hρ hA hf hg w.u 0 ω)
    (Source.Expansion.leg_path hρ hA hf hg w.v z ω)).div_const (a^2)
  exact hh.differentiableAt.hasDerivAt

theorem derivative_weighted (hs : Series K (partition F f g)) :
    HasDerivAt (weighted F w a f ω J i g) (derivative F w a f ω J i g / 2) 0 := by
  have hp : 0 < F.mass f := Source.Insertion.mass_pos (Frame.covered_weight hρ hf)
  have he : partition F f g 0 = 1 := by
    simp only [partition,affine,zero_div,zero_smul,add_zero,div_self (pow_ne_zero 2 hp.ne')]
  have hd := derivative_reading (w := w) (a := a) (J := J) (i := i) (ω := ω) hρ hA hf hg
  have ht := (hasDerivAt_id' (0:ℝ)).div_const 2
  have hi : HasDerivAt (change F w a f ω J i g) (derivative F w a f ω J i g / 2) 0 := by
    have hh := hd
    rw [← zero_div (2:ℝ)] at hh
    have hj := (hh.comp 0 ht).sub_const (reading F w a f ω J i)
    rw [mul_one_div] at hj
    exact hj
  have hj := hi.mul hs.differentiableAt.hasDerivAt
  rw [change_zero,he,mul_one,zero_mul,add_zero] at hj
  exact hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
