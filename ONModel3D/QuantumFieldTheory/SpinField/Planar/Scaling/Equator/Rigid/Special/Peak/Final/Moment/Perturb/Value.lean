module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Direction.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Interpolate.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Remainder
import Mathlib.Tactic.Ring

/-! Center the real moment at the original positive field before multiplying by the partition ratio. -/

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

def reading (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) :=
  ∑ z ∈ box (F.extent w.L), J z * coefficient F w.a w.L i z * (F.pair w.u w.v z f ω / a^2)

def change (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (g : Point 2 → ℝ) (t : ℝ) :=
  reading F w a (affine f g (t/2)) ω J i - reading F w a f ω J i

def partition (F : Frame) (f g : Point 2 → ℝ) (t : ℝ) :=
  F.mass (affine f g (t/2))^2 / (F.mass f)^2

def weighted (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (g : Point 2 → ℝ) (t : ℝ) :=
  change F w a f ω J i g t * partition F f g t

theorem change_zero : change F w a f ω J i g 0 = 0 := by
  simp only [change,affine,zero_div,zero_smul,add_zero,sub_self]

theorem reading_at :
    reading F w a (affine f g t) ω J i =
      ∑ z ∈ box (F.extent w.L), J z * coefficient F w.a w.L i z *
        vary F a w.u w.v z f g ω t := rfl

theorem series_bound {r : ℝ → ℝ} (h : Series K r)
    (ht : t ∈ Icc (0:ℝ) (1/2)) : |r t| ≤ 2*K := by
  have hm : |t| ≤ 1/2 := (abs_of_nonneg ht.1).trans_le ht.2
  have ha : ∀ i, |h.choose i * (1:ℝ)^i| ≤ K := by simpa using h.choose_spec.1
  simpa only [Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one] using
    Source.Expansion.remainder (f := r) one_pos h.nonneg ha
      (h.choose_spec.2 t (hm.trans_lt (by norm_num))) hm 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
