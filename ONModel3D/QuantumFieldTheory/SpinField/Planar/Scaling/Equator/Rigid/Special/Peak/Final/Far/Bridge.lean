module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate the connected reading after division by the punctured partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

structure Bridge (F : Frame) {B : ℝ} (P : Pricing F.ν B) (R ε A : ℝ)
    (f g : Point 2 → ℝ) (V W : Family) : Prop where
  big : 1 ≤ R
  window : Window F P f g (F.mass f)
  dose_le : dose R ≤ 1
  positive : ∀ t ∈ Icc (0:ℝ) 1, PositiveSource (affine f g t) B
  start : |cov F f (V f) (W f)| ≤ R^(-(16/5:ℝ))
  price : ∃ (V' W' : Family) (z : Site) (d M N : ℝ), Pole F P d 0 V' M ∧ Pole F P d z W' N ∧
    20*d ≤ dist (F.position 0) (F.position z) ∧ 8*M*N*P.C^2 ≤ R^(1+14*A) ∧
    ∀ t ∈ Icc (0:ℝ) 1, let y := affine f g t
    dist (cov F y (V y) (W y)) (cov F y (V' y) (W' y)) * P.C^2 ≤ R^(-(20:ℝ)) ∧
    |cov F y (V y) (W y)| * P.C^2 ≤ R^(3*ε)

theorem Bridge.restore (h : Bridge F P R ε A f g V W) (hr : Interpolation R ε A) :
    let y := affine f g (dose R)
    |cov F y (V y) (W y)| ≤ R^(-(25/8:ℝ)) := by
  intro y
  obtain ⟨V',W',z,d,M,N,hv,hw,hd,hk,hq⟩ := h.price
  have he : dose R ∈ Icc (0:ℝ) 1 := by
    have hi := zero_lt_one.trans_le h.big
    exact ⟨by unfold dose; positivity,h.dose_le⟩
  have h₀ : |ratio F f g V W 0| ≤ R^(-(16/5:ℝ)) := by
    rw [ratio_zero h.window]
    exact h.start
  have hh := hr _ (ratio F f g V W) ((series hv hw h.window hd).mono hk)
  have hb : ∀ t ∈ Icc (0:ℝ) (1/2), |ratio F f g V' W' t - ratio F f g V W t| ≤
      R^(-(20:ℝ)) ∧ |ratio F f g V W t| ≤ R^(3*ε) := by
    intro t ht
    have ht' : t/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    have hc := mass h.window ht' (h.positive _ ht')
    have hl := pow_le_pow_left₀ (zero_le_one.trans hc.1) hc.2 2
    simp only [ratio_eq,← sub_mul,abs_mul,abs_pow,sq_abs]
    rw [abs_sub_comm]
    have hj := hq _ ht'
    dsimp only at hj
    rw [Real.dist_eq] at hj
    exact ⟨(mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans hj.1,
      (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans hj.2⟩
  have h₁ := hh hb h₀
  simp only [ratio_eq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),abs_mul,
    abs_pow,sq_abs] at h₁
  exact (le_mul_of_one_le_right (abs_nonneg _)
    (one_le_pow₀ (mass h.window he (h.positive _ he)).1)).trans h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
