module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Scale.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge both readings at the same wall before using the polynomial interpolation estimate. -/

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

def sensor (P : Pricing ν B) (U C : ℝ) := fee P.A P.C (3/4) U C P.K

def wall (S : Schedule ν B) (b : ℝ) := S.T.margin*b

def nominal (R ε : ℝ) := R^(2*ε)

def cutCost (R ε A : ℝ) := nominal R ε*(R^(-A))^(-(7:ℝ))

def error (R : ℝ) := R^(-(26:ℝ))

structure Quote (S : Schedule ν B) (b U C R A ε : ℝ) : Prop where
  big : 1 ≤ R
  low : R^(-A) ≤ b
  price : (sensor S.P U C + S.P.A*S.P.K) * (wall S b)^(-(3/4:ℝ)) ≤ nominal R ε
  scalar : S.full*b^(-(4:ℝ)) ≤ nominal R ε
  spin : S.P.A*S.P.K ≤ nominal R ε
  high : S.high ≤ nominal R ε
  open_cost : sensor S.P U C * (R^(-A))^(9/4-3/4:ℝ) ≤ error R
  change : S.fee*b^(-(5:ℝ))*(R^(-A))^(S.σ/2) ≤ error R
  analytic : 8*cutCost R ε A*cutCost R ε A*S.P.C^2 ≤ R^(1+14*A)
  residual : (S.N*error R*nominal R ε + S.N*(error R+nominal R ε)*error R)*S.P.C^2 ≤
    R^(-(20:ℝ))
  full : S.N*nominal R ε*nominal R ε*S.P.C^2 ≤ R^(3*(10*ε))

theorem connect (h : Window F S.P f g (F.mass f)) (hq : Quote S b U C R A ε)
    (hv : Pole F S.P b 0 V M) (hw : Pole F S.P b z W N)
    (hl : M ≤ cutCost R ε A) (hr : N ≤ cutCost R ε A) (hm : 0 ≤ N)
    (hd : 20*b ≤ dist (F.position 0) (F.position z)) {V₀ W₀ : Family}
    (hs : |cov F f (V₀ f) (W₀ f)| ≤ R^(-(16/5:ℝ)))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, PositiveSource (affine f g t) B)
    (he : ∀ t ∈ Icc (0:ℝ) 1, let y := affine f g t
      F.Pairing y z (wall S b) (wall S b) S.N ∧
      Paid (F.region 0 (wall S b)) (F.site y) (V₀ y) (nominal R ε) ∧
      Paid (F.region z (wall S b)) (F.site y) (W₀ y) (nominal R ε) ∧
      Paid (F.region 0 (wall S b)) (F.site y) (V₀ y - V y) (error R) ∧
      Paid (F.region z (wall S b)) (F.site y) (W₀ y - W y) (error R)) :
    Bridge F S.P R (10*ε) A f g V₀ W₀ := by
  have hp := zero_lt_one.trans_le hq.big
  refine ⟨hq.big,h,rpow_le_one_of_one_le_of_nonpos hq.big (by norm_num),hf,hs,
    V,W,z,b,M,N,hv,hw,hd,le_trans ?_ hq.analytic,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
      hr hm (by unfold cutCost nominal; positivity)) (sq_nonneg _)
  intro t ht
  obtain ⟨hy,ha,hb,hc,hd'⟩ := he t ht
  exact ⟨(mul_le_mul_of_nonneg_right (Cloud.cov_error hy ha hb hc hd') (sq_nonneg _)).trans
    hq.residual,(mul_le_mul_of_nonneg_right (hy.cov ha hb) (sq_nonneg _)).trans hq.full⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
