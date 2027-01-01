module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price both translated envelopes by the same polynomial in the chart parameter. -/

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

open Source.Lattice (Units scalePrice stretch lengthCost sourcePrice fieldCost chartDecay)
open Equator.Quiet.Profile.Insertion (cut cut_mem Edge)
variable {c y p₀ : Point 2} {σ m : ℝ}

def coefficient (B C D : ℝ) := (1+128*C+D)*(B^2*72^3)*3^(17/4:ℝ)

theorem length_cost (hk : 1 ≤ K) : lengthCost K ≤ 72*K^6 := by
  have ht : stretch K ≤ 3*K^2 := by unfold stretch; nlinarith only [hk]
  have hp := zero_lt_one.trans_le hk
  have hh : 0 ≤ stretch K := by unfold stretch; positivity
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh ht 2)
    (by positivity : 0 ≤ 8*K^2)).trans_eq (by ring)

theorem source_cost (hk : 1 ≤ K) (B : ℝ) : sourcePrice B K ≤ B^2*72^3*K^18 := by
  have hi := zero_le_one.trans (Lattice.lengthCost_one hk)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi (length_cost hk) 3)
    (sq_nonneg B)).trans_eq (by ring)

theorem field_cost (hk : 1 ≤ K) (hc : 0 ≤ C) (hd : 0 ≤ D) (B : ℝ) :
    (sourcePrice B K + fieldCost K B C D)*3^(17/4:ℝ) ≤ coefficient B C D*K^20 := by
  have hp := zero_lt_one.trans_le hk
  have ht := source_cost hk B
  have hu := ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hk (show 18 ≤ 20 by decide)) (by positivity))
  have he : fieldCost K B C D = 128*C*sourcePrice B K*K^2 + D*sourcePrice B K := by
    unfold fieldCost sourcePrice
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right (add_le_add hu
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ 128*C)) (sq_nonneg _)) (mul_le_mul_of_nonneg_left hu hd)))
    (by positivity : 0 ≤ (3:ℝ)^(17/4:ℝ))).trans_eq ?_
  unfold coefficient
  ring

theorem powers (hR : 1 ≤ R) (hk : 1 ≤ K) (h : K ≤ R^(1/1000:ℝ))
    (hc : 0 ≤ C) (hd : 0 ≤ D) (B : ℝ) :
    lengthCost K ≤ 72*R^((1/1000:ℝ)*6) ∧
    (sourcePrice B K + fieldCost K B C D)*3^(17/4:ℝ) ≤
      coefficient B C D*R^((1/1000:ℝ)*20) := by
  have h₁ := zero_le_one.trans hk
  have h₂ := zero_le_one.trans hR
  constructor
  · refine (length_cost hk).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h 6)
      (by norm_num : (0:ℝ) ≤ 72)).trans_eq ?_)
    rw [← rpow_mul_natCast h₂]
    norm_num
  refine (field_cost hk hc hd B).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h 20)
    (by unfold coefficient; positivity : 0 ≤ coefficient B C D)).trans_eq ?_)
  rw [← rpow_mul_natCast h₂]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
