module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scale for the comparison holes is chosen independently of the moving correction. -/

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

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

theorem quote (S : Schedule ν B) (h : 0 ≤ S.C) (hb : 0 < b)
    (ha : 0 < A) (hA : 30 ≤ A*(S.σ/2)) (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (U C : ℝ) :
    ∀ᶠ R in atTop, Quote (Scale.stretch S (R^ε)) b U C R A ε := by
  have hs : S.σ ≤ 1 := by linarith only [S.exponent.2,S.T.E.test.small]
  have he := tendsto_rpow_atTop (show 0 < 2*ε by linarith only [hε.1])
  have he' : ε < 2*ε := by linarith only [hε.1]
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_neg_atTop ha).eventually_le_const hb,
    he.eventually_ge_atTop ((sensor S.P U C + S.P.A*S.P.K) * (wall S b)^(-(3/4:ℝ))),
    absorb he' (S.full*b^(-(4:ℝ))),he.eventually_ge_atTop (S.P.A*S.P.K),
    absorb he' S.high,absorb (show -A*(9/4-3/4) < -(26:ℝ) by
      linarith only [mul_le_mul_of_nonneg_left hs ha.le,hA,ha]) (sensor S.P U C),
    absorb (show ε + (-A)*(S.σ/2) < -(26:ℝ) by linarith only [hA,hε.2])
      (S.fee*b^(-(5:ℝ))),analytic hε.2 S.P.C A,residual hε.2 S.N S.P.C,
    both hε.1 S.N S.P.C] with R hR h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  have hp := zero_lt_one.trans_le hR
  have hy := one_le_rpow hR hε.1.le
  refine ⟨hR,h₁,h₂,?_,h₄,(Scale.high h hy).trans h₅,?_,?_,h₈,h₉,h₁₀⟩
  · exact (mul_le_mul_of_nonneg_right (Scale.full S hy) (by positivity :
      0 ≤ b^(-(4:ℝ)))).trans ((le_of_eq (by ring)).trans h₃)
  · rw [← rpow_mul hp.le]
    exact h₆
  rw [rpow_add hp] at h₇
  rw [← rpow_mul hp.le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Scale.fee S hy)
    (by positivity : 0 ≤ b^(-(5:ℝ)))) (by positivity)).trans ?_
  exact (le_of_eq (by simp only [Scale.stretch]; ring)).trans h₇

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
