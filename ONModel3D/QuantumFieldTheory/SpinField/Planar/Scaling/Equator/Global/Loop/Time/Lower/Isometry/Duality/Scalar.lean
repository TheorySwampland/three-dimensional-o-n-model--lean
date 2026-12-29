module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Duality.Pure
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic

/-! Reduce an arbitrary commuting operator to self-adjoint operators
and then to positive contractions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open MeasureTheory Matrix ContinuousLinearMap
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Light.Edge (digit digit_star)
open Light.Plane (Whole)
open NonGaussian (betaChi)
open scoped InnerProductSpace ComplexConjugate ComplexOrder ComplexStarModule

section Reduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Op" => H →L[ℂ] H

private theorem shifted_positive (A : Op) (hA : IsSelfAdjoint A) {k : ℝ} (hk : ‖A‖ ≤ k) :
    ((k:ℂ) • (1:Op) + A).IsPositive := by
  refine isPositive_def'.mpr ⟨?_,fun x => ?_⟩
  · rw [isSelfAdjoint_iff]
    rw [star_add,star_smul,star_one,hA.star_eq,Complex.star_def,Complex.conj_ofReal]
  have hb : ‖inner ℂ (A x) x‖ ≤ k*‖x‖^2 := calc
    _ ≤ ‖A x‖*‖x‖ := norm_inner_le_norm _ _
    _ ≤ (k*‖x‖)*‖x‖ := mul_le_mul_of_nonneg_right (A.le_of_opNorm_le hk x) (norm_nonneg _)
    _ = _ := by ring
  have hl := (neg_le_neg ((Complex.abs_re_le_norm _).trans hb)).trans (neg_abs_le _)
  have hx : (inner ℂ x x).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  change 0 ≤ (inner ℂ ((k:ℂ) • x + A x) x).re
  rw [inner_add_left,Complex.add_re,inner_smul_left (𝕜 := ℂ) x x (k:ℂ),
    Complex.conj_ofReal,Complex.re_ofReal_mul,hx]
  linarith only [hl]

private theorem scalar_selfAdjoint {S : Set Op}
    (hp : ∀ B : Op, B.IsPositive → (1-B).IsPositive →
      (∀ T ∈ S, Commute B T) → ∃ c : ℂ, B = c • 1)
    (A : Op) (hA : IsSelfAdjoint A) (hcomm : ∀ T ∈ S, Commute A T) :
    ∃ c : ℂ, A = c • 1 := by
  let k := ‖A‖+1
  have hkA : ‖A‖ ≤ k := le_add_of_nonneg_right zero_le_one
  have hk : 0 < k := add_pos_of_nonneg_of_pos (norm_nonneg A) zero_lt_one
  let t := (2*k)⁻¹
  have ht : 0 ≤ (t:ℂ) := Complex.zero_le_real.mpr (by dsimp only [t]; positivity)
  let X : Op := (k:ℂ) • 1 + A
  let B : Op := (t:ℂ) • X
  have hmul : (2*(k:ℂ))*(t:ℂ) = 1 := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_mul]
    have ht' : (2*k)*t = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero hk.ne')
    rw [ht',Complex.ofReal_one]
  have htwo : (t:ℂ)*(k:ℂ)+(t:ℂ)*(k:ℂ) = 1 := by
    calc
      _ = (2*(k:ℂ))*(t:ℂ) := by ring
      _ = _ := hmul
  have hone : (1:Op) = ((t:ℂ)*(k:ℂ)) • 1 + ((t:ℂ)*(k:ℂ)) • 1 := by
    rw [← add_smul,htwo,one_smul]
  have hsub : 1-B = (t:ℂ) • ((k:ℂ) • (1:Op) + -A) := by
    dsimp only [B,X]
    rw [smul_add,smul_add,smul_smul,smul_neg]
    nth_rw 1 [hone]
    abel
  have hB : B.IsPositive := (shifted_positive A hA hkA).smul_of_nonneg ht
  have hBc : (1-B).IsPositive := by
    rw [hsub]
    exact (shifted_positive (-A) hA.neg (by simpa only [norm_neg] using hkA)).smul_of_nonneg ht
  have hBC (T : Op) (hT : T ∈ S) : Commute B T :=
    (((Commute.one_left T).smul_left (k:ℂ)).add_left (hcomm T hT)).smul_left (t:ℂ)
  obtain ⟨c,hc⟩ := hp B hB hBc hBC
  have hX : (2*(k:ℂ)) • B = X := by
    dsimp only [B]
    rw [smul_smul,hmul,one_smul]
  refine ⟨(2*(k:ℂ))*c-(k:ℂ),?_⟩
  calc
    A = X - (k:ℂ) • 1 := by dsimp only [X]; abel
    _ = _ := by rw [← hX,hc,smul_smul,sub_smul]

private theorem scalar_reduction {S : Set Op} (hS : Set.MapsTo star S S)
    (hp : ∀ B : Op, B.IsPositive → (1-B).IsPositive →
      (∀ T ∈ S, Commute B T) → ∃ c : ℂ, B = c • 1)
    (A : Op) (hcomm : ∀ T ∈ S, Commute A T) :
    ∃ c : ℂ, A = c • 1 := by
  have hstar (T : Op) (hT : T ∈ S) : Commute (star A) T :=
    (hcomm (star T) (hS hT)).star_left
  have hr (T : Op) (hT : T ∈ S) : Commute (ℜ A : Op) T := by
    rw [realPart_apply_coe]
    exact ((hcomm T hT).add_left (hstar T hT)).smul_left _
  have hi (T : Op) (hT : T ∈ S) : Commute (ℑ A : Op) T := by
    rw [imaginaryPart_apply_coe]
    exact (((hcomm T hT).sub_left (hstar T hT)).smul_left _).smul_left _
  obtain ⟨a,ha⟩ := scalar_selfAdjoint hp (ℜ A : Op) (ℜ A).property hr
  obtain ⟨b,hb⟩ := scalar_selfAdjoint hp (ℑ A : Op) (ℑ A).property hi
  refine ⟨a+Complex.I*b,?_⟩
  calc
    A = (ℜ A : Op) + Complex.I • (ℑ A : Op) := (realPart_add_I_smul_imaginaryPart A).symm
    _ = _ := by rw [ha,hb,smul_smul,add_smul]

end Reduction

theorem scalar {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (A : Whole ν →L[ℂ] Whole ν)
    (hcomm : ∀ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ), Commute A (digit hν s X)) :
    ∃ c : ℂ, A = c • 1 := by
  let S : Set (Whole ν →L[ℂ] Whole ν) := {T | ∃ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ),
    T = digit hν s X}
  have hS : Set.MapsTo star S S := by
    rintro _ ⟨s,X,rfl⟩
    exact ⟨s,star X,(digit_star hν s X).symm⟩
  refine scalar_reduction hS (fun B hB hBc hc => ?_) A ?_
  · exact scalar_of_positive hν B hB hBc (fun s X => hc _ ⟨s,X,rfl⟩)
  · rintro _ ⟨s,X,rfl⟩
    exact hcomm s X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
