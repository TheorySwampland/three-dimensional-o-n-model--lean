module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-sided test restores a small source near the scalar without an inverse power of the lattice scale. -/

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

def dose (R : ℝ) := R^(-(4:ℝ))

def Interpolation (R ε A : ℝ) :=
  ∀ X Y : ℝ → ℝ, Series (R^(1+14*A)) X →
    (∀ t ∈ Icc (0:ℝ) (1/2), |X t - Y t| ≤ R^(-(20:ℝ)) ∧ |Y t| ≤ R^(3*ε)) →
    |Y 0| ≤ R^(-(16/5:ℝ)) → |Y (2*dose R)| ≤ R^(-(25/8:ℝ))

theorem interpolation (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (A : ℝ) :
    ∀ᶠ R in atTop, Interpolation R ε A := by
  obtain ⟨n,hn,hk⟩ := choose_degree hε.1 A
  obtain ⟨C,_,hc⟩ := Tail.forward hn
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_neg_atTop hε.1).eventually_le_const (by norm_num : (0:ℝ)<1/2),
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4)).eventually_le_const
      (by norm_num : (0:ℝ)<1/8),
    absorb (show 5*ε-4 < -(25/8:ℝ) by linarith only [hε.2]) (6*C),
    absorb (show -(20:ℝ) < -(25/8:ℝ) by norm_num) 6,
    absorb (show -(16/5:ℝ) < -(25/8:ℝ) by norm_num) 3]
    with R hr hh hd h₁ h₂ h₃
  intro X Y hx hy h₀
  have hp := zero_lt_one.trans_le hr
  have hi : R^(-(20:ℝ)) ≤ R^(3*ε) :=
    rpow_le_rpow_of_exponent_le hr (by linarith only [hε.1])
  have ht : 2*dose R ∈ Icc (0:ℝ) (1/4) :=
    ⟨by unfold dose; positivity,by unfold dose; linarith only [hd]⟩
  have hj := hc ⟨by positivity,hh⟩ (by positivity) (by positivity)
    ((hk R hr).trans hi) hi hx hy _ ht
  have he : R^(5*ε-4) = R^(3*ε)/(R^(-ε))^2*dose R := by
    rw [dose,← rpow_mul_natCast hp.le,← rpow_sub hp,← rpow_add hp]
    push_cast
    congr 1
    ring
  rw [he] at h₁
  rw [show C*R^(3*ε)/(R^(-ε))^2*(2*dose R) = 2*C*(R^(3*ε)/(R^(-ε))^2*dose R) by ring] at hj
  linarith only [h₁,h₂,h₃,h₀,hj,abs_sub_abs_le_abs_sub (Y (2*dose R)) (Y 0)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
