module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Iteration

/-! For the positive-field comparison it suffices to estimate a neutral
table of four separated double labels. The separation is one fixed
fraction of the box size, chosen after the true susceptibility history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open Critical (slidingConstant slidingConstant_pos)
open Scaling.Record.Axis (density_upper)
open Four (price excess Fits)

variable {ν : State} {δ A a h : ℝ}

/-- The comparison constant B multiplies the amplitude of each
double label, including in the hypothesis at smaller dyadic radii. -/
def Four.Separated (ν : State) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ a K : ℝ, 0 < a ∧ 0 < K ∧
    ∀ i : ℕ, ∀ h : ℝ, 0 < h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^(i+k))) →
      ∀ B : ℝ, 1 ≤ B →
        (∀ d : ℕ, d ≤ i+k → Real.sqrt (Charge.axial (state h) (2^d)) ≤ price ν B d) →
        ∀ o : Site, ∀ F : Finset Site, Fits F o (i+k) →
          Trail.ChargeBound h F (2^i) (K * price ν B (i+k) ^ 4)

theorem inner_level (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a) {s t : ℕ}
    (ht : 1 ≤ t) (hts : t ≤ s)
    (hm : magnet h ≤ a / Real.sqrt slidingConstant * Real.sqrt (boxDensity ν s)) :
    magnet h ≤ a * Real.sqrt (boxDensity ν t) := by
  have hc := slidingConstant_pos
  have hx := boxDensity_pos hν ht
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (ht.trans hts)
  have hu : boxDensity ν s ≤ slidingConstant * boxDensity ν t := by
    refine (density_upper hν ht hts).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc.le ((div_le_one hs).mpr (Nat.cast_le.mpr hts))) hx.le
  refine hm.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (by positivity)).trans_eq ?_)
  rw [Real.sqrt_mul hc.le,← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hc).ne']

theorem neutral_of_separated (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (hs : Four.Separated ν) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      magnet h ≤ c * Real.sqrt (boxDensity ν (2^j)) →
      Charge.axial (state h) (2^j) ≤ B * Charge.axial ν (2^j) := by
  obtain ⟨k,hk,ht⟩ := Four.contraction hν hδ hA hy
  obtain ⟨a,K,ha,hK,hq⟩ := hs k hk
  have hc := slidingConstant_pos
  refine neutral_of_trail hν hδ hA hy
    (by positivity : 0 < a / Real.sqrt slidingConstant)
    (Four.budget_pos hν k hK) fun j h hh hm hp => ?_
  have hB := Four.one_le_excess hν hh j
  refine Four.fourth hν hh hK hk (ht _ (zero_lt_one.trans_le hB)) fun i hi =>
    hq i h hh (inner_level hν ha (one_le_pow₀ one_le_two)
      (Nat.pow_le_pow_right (by decide) hi) hm) _ hB fun d hd =>
        Four.price_bound hν hh hp d (hd.trans hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
