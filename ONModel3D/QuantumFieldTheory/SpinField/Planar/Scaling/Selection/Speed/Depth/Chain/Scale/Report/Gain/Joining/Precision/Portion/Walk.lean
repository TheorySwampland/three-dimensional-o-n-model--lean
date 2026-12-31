module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Fraction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Traverse a finite batch in decreasing radius. A step sees
only previously retained factors. Summing the single-annulus
charges costs the number of steps, independently of all reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Finset ι} {X : ι → Ω → ℝ}
    {H T : Ω → ℝ} {κ θ : ℝ} {level : ι → ℕ}

def Walk (μ : Measure Ω) (X : ι → Ω → ℝ) (level : ι → ℕ)
    (S : Finset ι) (κ : ℝ) (H T : Ω → ℝ) : Prop :=
  ∀ i ∈ S, ∀ s ⊆ S, i ∉ s → (∀ j ∈ s, level j ≤ level i) →
    value μ (H*(∏ j ∈ s, X j)*T) ≤
      κ⁻¹ * value μ T * value μ (H*∏ j ∈ s, X j) +
        value μ (H*(∏ j ∈ s, X j)*X i*T)

theorem Walk.cost (h : Walk μ X level S κ H T) (hx : ∀ i, UnitTest (X i))
    (hk : 0 < κ) (hh : Integrable H μ) (hh₀ : 0 ≤ᵐ[μ] H) (ht : 0 ≤ value μ T) :
    value μ (H*T) ≤ (S.card:ℝ)*κ⁻¹*value μ T*value μ H +
      value μ (H*(∏ i ∈ S, X i)*T) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp
    obtain ⟨i,hi,hm⟩ := exists_max_image S level hs
    let s := S.erase i
    have hsub : s ⊆ S := erase_subset _ _
    have hs' : Walk μ X level s κ H T :=
      fun j hj t ht => h j (hsub hj) t (ht.trans hsub)
    have h₁ := ih s (erase_ssubset hi) hs'
    have h₂ := h i hi s hsub (notMem_erase _ _) fun j hj => hm j (hsub hj)
    have h₃ : value μ (H*∏ j ∈ s, X j) ≤ value μ H := by
      rw [mul_comm]
      refine integral_mono_ae ((UnitTest.prod hx s).integrable_mul hh) hh ?_
      filter_upwards [hh₀] with ω hw
      exact mul_le_of_le_one_left hw ((UnitTest.prod hx s).upper ω)
    refine h₁.trans ((add_le_add le_rfl (h₂.trans (add_le_add
      (mul_le_mul_of_nonneg_left h₃ (mul_nonneg (inv_nonneg.mpr hk.le) ht)) le_rfl))).trans_eq ?_)
    have he : (S.card:ℝ) = (s.card:ℝ)+1 := by
      exact_mod_cast (card_erase_add_one hi).symm
    rw [he,← prod_erase_mul _ _ hi]
    rw [← mul_assoc H (∏ j ∈ S.erase i, X j) (X i)]
    dsimp only [s]
    ring

theorem settled (hθ : 0 < θ) (H T : Ω → ℝ) (S : Finset ι) (X : ι → Ω → ℝ) :
    value μ (H*(∏ i ∈ S, X i)*T) = θ^S.card * value μ (H*token X θ S*T) := by
  rw [value,value,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Pi.mul_apply,token]
  rw [← mul_assoc,mul_left_comm (θ^S.card),mul_div_cancel₀ _ (pow_pos hθ S.card).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
