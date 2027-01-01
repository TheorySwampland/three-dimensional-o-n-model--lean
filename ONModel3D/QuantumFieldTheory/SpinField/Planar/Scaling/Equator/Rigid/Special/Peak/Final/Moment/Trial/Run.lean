module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the actual and reset aperture covariances with a positive real background. -/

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

namespace Trial

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

structure Run (F : Frame) {B : ℝ} (S : Schedule F.ν B) (a l q X b u v : ℝ)
    (z : Site) (f g ω : Point 2 → ℝ) (K : ℝ) : Prop where
  line : Line F S a l q X b u v z f 0 ω
  envelope : Envelope F S f g K
  positive : ∀ t ∈ Icc (0:ℝ) (1/2), PositiveSource (affine f g (t/2)) B
  paired : ∀ t ∈ Icc (0:ℝ) (1/2), F.Pairing (affine f g (t/2)) z
    (S.T.margin*b) (S.T.margin*b) S.N
  smooth : ∀ t ∈ Icc (0:ℝ) (1/2), ∀ j ∈ ({0,z} : Finset Site),
    Source.Cloud.Regular (affine f g (t/2)) (F.position j) S.σ S.H b

namespace Run
variable (h : Run F S a l q X b u v z f g ω K)
include h

theorem centered :
    |F.pair u v z f ω / a^2| ≤ S.N*(S.full*b^(-(4:ℝ)))*(S.full*b^(-(4:ℝ))) := by
  have hw := h.line
  have h0 : affine f 0 0 = f := by simp [affine]
  have ht : |(0:ℝ)| ≤ 1 := by norm_num
  have hf := hw.segment.positive _ ht
  have hr := hw.regular _ ht
  have hp := hw.pairing _ ht
  rw [h0] at hf hr hp
  have hu := Source.Expansion.comparison hw.slice hw.ready rfl hw.small S.exponent hw.slow
    S.edge S.pos hf S.holder (hr 0 (by simp)) (hw.unit 0 (by simp)) hw.left
  have hv := Source.Expansion.comparison hw.slice hw.ready rfl hw.small S.exponent hw.slow
    S.edge S.pos hf S.holder (hr z (by simp)) (hw.unit z (by simp)) hw.right
  rw [Source.Cloud.pair_leg]
  exact hp.cov hu.1 hv.1

theorem comparison (hr : r ∈ Icc l b) (ht : t ∈ Icc (0:ℝ) (1/2)) (V : ℝ) :
    |Source.Expansion.adjusted F a u v z f g ω V r t / F.mass f^2 -
      Source.Expansion.weighted F a u v z f g ω V t / F.mass f^2| ≤
       ((S.N*S.fee*S.full + S.N*(S.fee+S.full)*S.fee)*(8*K)) *
         b^(-(10:ℝ))*r^(S.σ/2) := by
  have hw := h.line
  have hf := h.positive _ ht
  have hu := Source.Expansion.comparison hw.slice hw.ready rfl hw.small S.exponent hw.slow
    S.edge S.pos hf S.holder (h.smooth t ht 0 (by simp)) (hw.unit 0 (by simp)) hw.left
  have hv := Source.Expansion.comparison hw.slice hw.ready rfl hw.small S.exponent hw.slow
    S.edge S.pos hf S.holder (h.smooth t ht z (by simp)) (hw.unit z (by simp)) hw.right
  have he := Source.Cloud.cov_error (h.paired _ ht) hu.1 hv.1 (hu.2 r hr) (hv.2 r hr)
  have hm : |partition F f g t| ≤ 8*K :=
    (series_bound h.envelope.mass ht).trans_eq (by ring)
  have hy := Source.Expansion.error_price {S with M := 1}
    hw.range.1 ⟨hw.ready.positive.trans_le hr.1,hr.2⟩ le_rfl
  rw [Real.dist_eq] at he
  simp only [one_pow,mul_one,Source.Expansion.Schedule.error] at hy
  rw [← sub_div,Source.Expansion.adjusted,Source.Expansion.weighted,
    sub_mul,sub_sub_sub_cancel_right,Source.Expansion.measured,← sub_mul,
    Source.Expansion.response,Source.Cloud.pair_leg,mul_div_assoc,abs_mul,abs_sub_comm]
  have hb := mul_le_mul (he.trans hy) hm (abs_nonneg _) ((abs_nonneg _).trans (he.trans hy))
  exact hb.trans_eq (by dsimp only [Source.Expansion.Schedule.full,Source.Expansion.Schedule.fee,Source.Expansion.Schedule.Q]; ring)

end Run
end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
