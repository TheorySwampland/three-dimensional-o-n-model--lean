module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Direction.Read
import Mathlib.Tactic.Ring

/-! The affine derivative is linear for signed, compactly supported perturbations. -/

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

variable (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f)
include hρ hA hf

theorem derivative_smul (hg : CompactSource g) (t : ℝ) :
    derivative F w a f ω J i (t • g) = t * derivative F w a f ω J i g := by
  unfold derivative
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Source.Expansion.vary_smul hρ hA hf hg]
  ring

theorem derivative_affine (hg : CompactSource g) (hk : CompactSource k) (t : ℝ) :
    derivative F w a f ω J i (affine g k t) =
      derivative F w a f ω J i g + t * derivative F w a f ω J i k := by
  unfold derivative
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Source.Expansion.vary_affine hρ hA hf hg hk]
  ring

theorem derivative_add (hg : CompactSource g) (hk : CompactSource k) :
    derivative F w a f ω J i (g+k) =
      derivative F w a f ω J i g + derivative F w a f ω J i k := by
  simpa only [affine,one_smul,one_mul] using derivative_affine
    (w := w) (a := a) (ω := ω) (J := J) (i := i) hρ hA hf hg hk 1

theorem derivative_sub (hg : CompactSource g) (hk : CompactSource k) (t : ℝ) :
    derivative F w a f ω J i (t • (g-k)) =
      t * (derivative F w a f ω J i g - derivative F w a f ω J i k) := by
  have hm := Source.Expansion.compact hg hk (-1)
  rw [show g-k = affine g k (-1) by rw [affine,neg_one_smul,sub_eq_add_neg],
    derivative_smul hρ hA hf hm,derivative_affine hρ hA hf hg hk]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
