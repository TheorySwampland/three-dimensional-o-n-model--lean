module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Cut
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Angle.Crossing
import Mathlib.Tactic.Ring

/-! The inner observation is centered in the joined law. The outer
observation can then be centered in the next law. This makes the
transport identity a covariance identity without a parity restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open MeasureTheory hiding average
open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Gap.Pressure
open Twist (average)
open Sphere.Barrier.Angle

variable {Ω : Finset Site} {W A B C D E Z F G : Reading ↥Ω}
    {S T O P I J U : Finset ↥Ω} {k : ℝ}

def stepCost (k : ℝ) : ℝ := (k*k-1) * (2 * (1+(k*k)^2))

def entryCost (k : ℝ) : ℝ := ((k*k+1)*(1+k*k))^2

/-- A and B are the reference laws for the two successive inner
readings. N is the remaining exterior law after the first cut. -/
structure Gate (W A B N : Reading ↥Ω) (S T U : Finset ↥Ω) (k : ℝ) : Prop where
  pairing : Joint W A N S T (k*k)
  carry : ∀ F, Continuous F → Supported S F →
    ∃ L, Continuous L ∧ Supported U L ∧
      average B (L*L) ≤ stepCost k * average A (F*F) ∧
      average B (L*L) ≤ entryCost k * moment A F ^ 2 ∧
      ∀ G, Continuous G → Supported T G → covariance W F G ^ 2 ≤ k^2 * covariance N L G ^ 2

private theorem center_pair (A : Reading ↥Ω) (hW : Ferro W) (hF : Continuous F) (hG : Continuous G) :
    covariance W F G = average W (center W F * center A G) := by
  rw [mul_comm (center W F),← hW.covariance_eq A hG hF]
  rw [covariance,covariance,mul_comm F G,mul_comm (average W F)]

private theorem center_last (hW : Ferro W) (hF : Continuous F) (hG : Continuous G) :
    average W (F * center W G) = covariance W F G := by
  rw [mul_comm F,hW.average_center_mul W hG hF,covariance,mul_comm F G,mul_comm (average W F)]

theorem gate (hd : Disjoint O P) (hA : Ferro A) (hB : Ferro B)
    (hD : Ferro D) (hE : Ferro E) (hZ : Ferro Z)
    (ha : Supported O A) (hb : Supported P B) (hd' : Supported (I ∪ J) D)
    (he : Supported T E) (hz : Supported T Z) (hc : Supported U C)
    (hS : S ⊆ O) (hT : T ⊆ P) (hI : I ⊆ O) (hJ : J ⊆ P)
    (ho : O ⊆ U) (hj : J ⊆ U) (hi : Disjoint (S ∪ T) (I ∪ J)) (hk : 1 < k)
    (hp : Aligned A S I k) (hq : Aligned B T J k)
    (hw : W = A*B*D*E) (hb' : B = C*Z) :
    Gate W A B (B*E) S T U k := by
  subst W
  have hW := (hA.mul hB).mul hD
  have ht : Disjoint T J := Disjoint.mono Finset.subset_union_right Finset.subset_union_right hi
  have hu : Joint (A*B*D*E) A (B*E) S T (k*k) := by
    rw [mul_right_comm _ D E,mul_assoc A B E]
    refine joint hd hA (hB.mul hE) hD ha (product hb (he.mono hT)) hd' hS hT hI hJ hi hp ?_
    exact aligned_comm (aligned_mul hB hE (zero_le_one.trans hk.le) ht.symm he (aligned_comm hq))
  refine ⟨hu,?_⟩
  intro F hF hf
  have hm := hu.first hF hf
  let X := center (A*B*D*E) F
  have hX : Continuous X := continuous_center _ hF
  have hx : Supported S X := hf.center _
  let L := transfer T (A*B*D) A B X
  have hL : Continuous L := continuous_transfer T A hW hB hX
  refine ⟨L,hL,localized hZ hb' ha hc hz hd' ho hI hj hS hx,?_,?_,?_⟩
  · refine (bridge hd hA hB hD ha hb hd' hS hT hI hJ hi hk hp hq hX hx).trans ?_
    rw [stepCost,mul_assoc]
    exact mul_le_mul_of_nonneg_left (center_square hA hF hm)
      (sub_nonneg.mpr (one_lt_mul_of_lt_of_le hk hk.le).le)
  · have h := (joint hd hA hB hD ha hb hd' hS hT hI hJ hi hp hq).transport hX hx
    have hk₀ : 0 ≤ k*k+1 := add_nonneg (mul_self_nonneg _) zero_le_one
    refine h.trans ((pow_le_pow_left₀ (mul_nonneg hk₀ (moment_nonneg hA X))
      (mul_le_mul_of_nonneg_left (center_moment hA hF hm) hk₀) 2).trans_eq ?_)
    rw [← mul_assoc,mul_pow,entryCost]
  intro G hG hg
  have hN := hB.mul hE
  have h₀ : average (B*E) (center (B*E) G) = 0 := by rw [average,hN.center_integral hG,zero_div]
  rw [center_pair (B*E) hu.full hF hG,join A hW hB hE he hX (continuous_center _ hG)
    (hg.center _) h₀,center_last hN hL hG,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (factor_pos hW hB hE).le
    (balance_le hd hA hB hD hE ha hb hd' he hT hI ht hk hq) 2) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
end
