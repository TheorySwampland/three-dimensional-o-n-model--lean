module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Volume

/-! Compare normalized means from weight ratios at a single base point.
The error bound need only hold with the base point fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

variable {D : Finset Site} {F p q : (↥D → I) → ℝ} {B δ : ℝ}

private theorem centered_integral (hp : Continuous p) (hpos : ∀ u, 0 < p u)
    (hf : Continuous F) (m : ℝ) (u : ↥D → I) :
    (∫ v, (F v - m) * (p v / p u) ∂prior D) =
      (mean D p F - m) * (∫ v, p v / p u ∂prior D) := by
  have ht : 0 < ∫ v, p v ∂prior D := positive_integral amplitudePrior hp hpos
  simp only [← mul_div_assoc,integral_div,sub_mul]
  rw [integral_sub (f := fun v => F v * p v)
      ((hf.mul hp).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hp.const_mul m).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_const_mul,mean,div_mul_cancel₀ _ ht.ne']

theorem mean_le_of_ratio (hp : Continuous p) (hpos : ∀ u, 0 < p u)
    (hq : Continuous q) (hqpos : ∀ u, 0 < q u) (hf : Continuous F)
    (hf0 : ∀ u, 0 ≤ F u) (hf1 : ∀ u, F u ≤ 1) (u : ↥D → I)
    (hb : 0 < B) (hl : ∀ v, B⁻¹ ≤ p v / p u)
    (he : ∀ v, |p v / p u - q v / q u| ≤ δ) :
    mean D p F ≤ mean D q F + B * δ := by
  let m := mean D q F
  have hm : 0 ≤ m := mean_nonneg (fun v => (hqpos v).le) hf0
  have hm' : m ≤ 1 := mean_le_one hq hqpos hf hf1
  have h (v : ↥D → I) :
      (F v - m) * (p v / p u) - (F v - m) * (q v / q u) ≤ δ := by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hs : |F v - m| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [hm,hm',hf0 v,hf1 v])
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (he v)
  have hp' := hp.div_const (p u)
  have hq' := hq.div_const (q u)
  have hi : Integrable (fun v => (F v - m) * (p v / p u)) (prior D) :=
    ((hf.sub (continuous_const (y := m))).mul hp').integrable_of_hasCompactSupport
    (μ := prior D) (.of_compactSpace _)
  have hj : Integrable (fun v => (F v - m) * (q v / q u)) (prior D) :=
    ((hf.sub (continuous_const (y := m))).mul hq').integrable_of_hasCompactSupport
    (μ := prior D) (.of_compactSpace _)
  have hle := integral_mono (hi.sub hj) (integrable_const δ) h
  simp only [Pi.sub_apply] at hle
  rw [integral_sub hi hj,centered_integral hp hpos hf,centered_integral hq hqpos hf,
    show mean D q F - m = 0 from sub_self _,zero_mul,sub_zero,
    integral_const,probReal_univ,one_smul] at hle
  have hk : B⁻¹ ≤ ∫ v, p v / p u ∂prior D := by
    simpa using integral_mono (μ := prior D) (integrable_const B⁻¹)
      (hp'.integrable_of_hasCompactSupport (.of_compactSpace _)) hl
  have hn := (abs_nonneg _).trans (he u)
  apply le_of_mul_le_mul_right _ ((inv_pos.mpr hb).trans_le hk)
  rw [add_mul]
  rw [sub_mul,sub_le_iff_le_add,add_comm] at hle
  refine hle.trans (add_le_add le_rfl ?_)
  rw [mul_comm B,mul_assoc]
  exact le_mul_of_one_le_right hn ((mul_inv_cancel₀ hb.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hk hb.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
