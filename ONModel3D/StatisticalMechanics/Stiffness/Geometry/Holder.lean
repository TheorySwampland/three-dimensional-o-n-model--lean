module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Forms of the Hölder inequality for finite sums: a product of two fractional
powers, interpolation of the square between the first and a higher power, and
the lower power of a slope against a square weighted by a resistance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

variable {ι : Type*} {s : Finset ι}

/-- Two fractional powers with exponents of sum one. -/
theorem holder_split {f g : ι → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : α + β = 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, f i ^ α * g i ^ β ≤ (∑ i ∈ s, f i) ^ α * (∑ i ∈ s, g i) ^ β := by
  have hc : (1/α).HolderConjugate (1/β) := by
    refine Real.holderConjugate_iff.mpr ⟨?_, by simpa using h⟩
    rw [lt_div_iff₀ hα]
    linarith
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg s hc (fun i hi => Real.rpow_nonneg (hf i hi) _)
    fun i hi => Real.rpow_nonneg (hg i hi) _).trans (le_of_eq ?_)
  rw [one_div_one_div, one_div_one_div]
  congr 2 <;> refine Finset.sum_congr rfl fun i hi => ?_
  · rw [← Real.rpow_mul (hf i hi), mul_one_div_cancel hα.ne', Real.rpow_one]
  · rw [← Real.rpow_mul (hg i hi), mul_one_div_cancel hβ.ne', Real.rpow_one]

/-- The square between the first power and a power above two. -/
theorem interpolate (s : Finset ι) (u : ι → ℝ) {r : ℝ} (hr : 2 < r) :
    ∑ i ∈ s, u i ^ 2 ≤ (∑ i ∈ s, |u i|) ^ ((r-2)/(r-1)) * (∑ i ∈ s, |u i| ^ r) ^ (1/(r-1)) := by
  have h₁ : 0 < r - 1 := by linarith
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    (holder_split (div_pos (by linarith) h₁) (one_div_pos.mpr h₁) (by field_simp; ring)
      (fun i _ => abs_nonneg (u i)) fun i _ => Real.rpow_nonneg (abs_nonneg _) r)
  rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add' (abs_nonneg _) (by
    have : (r-2)/(r-1) + r*(1/(r-1)) = 2 := by field_simp; ring
    rw [this]; norm_num),
    show (r-2)/(r-1) + r*(1/(r-1)) = (2:ℕ) by push_cast; field_simp; ring,
    Real.rpow_natCast, sq_abs]

/-- A power below two against the square divided by a positive resistance. -/
theorem resistance (s : Finset ι) {g D : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) (hD : ∀ i ∈ s, 0 < D i)
    {p : ℝ} (hp : 0 < p) (hp' : p < 2) :
    (∑ i ∈ s, g i ^ p) ^ (2/p) ≤
      (∑ i ∈ s, g i ^ 2 / D i) * (∑ i ∈ s, D i ^ (p/(2-p))) ^ ((2-p)/p) := by
  have h₂ : 0 < 2 - p := by linarith
  have hA (i : ι) (hi : i ∈ s) : 0 ≤ g i ^ 2 / D i := div_nonneg (sq_nonneg _) (hD i hi).le
  have hB (i : ι) (hi : i ∈ s) : 0 ≤ D i ^ (p/(2-p)) := Real.rpow_nonneg (hD i hi).le _
  have h : ∑ i ∈ s, g i ^ p ≤ (∑ i ∈ s, g i ^ 2 / D i) ^ (p/2) *
      (∑ i ∈ s, D i ^ (p/(2-p))) ^ ((2-p)/2) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
      (holder_split (half_pos hp) (half_pos h₂) (by ring) hA hB)
    rw [Real.div_rpow (sq_nonneg _) (hD i hi).le, ← Real.rpow_natCast, ← Real.rpow_mul (hg i hi),
      ← Real.rpow_mul (hD i hi).le,
      show ((2:ℕ):ℝ) * (p/2) = p by push_cast; ring,
      show p/(2-p) * ((2-p)/2) = p/2 by field_simp,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hD i hi) _).ne']
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hg i hi) _) h
    (by positivity)).trans (le_of_eq ?_)
  have hS := Finset.sum_nonneg hA
  have hT := Finset.sum_nonneg hB
  rw [Real.mul_rpow (Real.rpow_nonneg hS _) (Real.rpow_nonneg hT _), ← Real.rpow_mul hS,
    ← Real.rpow_mul hT, show p/2*(2/p) = 1 by field_simp, Real.rpow_one,
    show (2-p)/2*(2/p) = (2-p)/p by field_simp]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
