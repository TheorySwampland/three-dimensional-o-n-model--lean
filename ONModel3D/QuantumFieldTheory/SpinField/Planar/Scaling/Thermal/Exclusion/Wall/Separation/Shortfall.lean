module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Replica

/-! A continuous test of a small density. Under the original law its
mass controls the cost of reversing a density approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {C a x : ℝ} {μ : Measure Spin} [IsProbabilityMeasure μ]
  {m X : Reading} {D : Set Site}

def shortfall (c x : ℝ) := max 0 (1 - c * x)

theorem shortfall_bound (hc : 0 ≤ C) (hx : 0 ≤ x) :
    shortfall C x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (mul_nonneg hc hx))⟩

theorem Valid.shortfall (hm : Valid m) (hc : 0 ≤ C) :
    Valid (fun σ => Patch.shortfall C (m σ)) :=
  ⟨measurable_const.max (measurable_const.sub (measurable_const.mul hm.1)),
    fun σ => shortfall_bound hc (hm.2 σ).1⟩

theorem shortfall_on (hm : DependsOn m D) :
    DependsOn (fun σ => shortfall C (m σ)) D :=
  fun _ _ hs => congrArg (shortfall C) (hm hs)

private theorem bounded (ha : 0 < a) (hc : 0 < C) (hx : 0 ≤ x) :
    C * (x * shortfall (C / a) x) ≤ a := by
  have hp := shortfall_bound (div_pos hc ha).le hx
  by_cases h : C * x ≤ a
  · rw [← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg hc.le hx) hp.2).trans h
  have hh : 1 ≤ C / a * x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,one_mul]
    exact (not_le.mp h).le
  rw [shortfall,max_eq_left (sub_nonpos.mpr hh),mul_zero,mul_zero]
  exact ha.le

theorem integral_shortfall (hm : Valid m) (ha : 0 < a) (hc : 0 < C) :
    C * (∫ σ, m σ * shortfall (C / a) (m σ) ∂μ) ≤ a := by
  have hi := ((hm.mul (hm.shortfall (div_pos hc ha).le)).int μ).const_mul C
  have hd := integral_mono hi (integrable_const a)
    (fun σ => bounded ha hc (hm.2 σ).1)
  rwa [integral_const_mul,integral_const,probReal_univ,one_smul] at hd

private theorem remainder (ha : 0 < a) (hc : 0 < C) (hx : 0 ≤ x)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    a * y ≤ a * shortfall (C / a) x + C * (x*y) := by
  have h₁ : a - C * x ≤ a * shortfall (C / a) x := by
    rw [shortfall]
    have he := mul_le_mul_of_nonneg_left (le_max_right 0 (1 - C / a * x)) ha.le
    rw [mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ ha.ne'] at he
    linarith only [he]
  have h₂ := mul_le_mul_of_nonneg_right h₁ hy.1
  have h₃ := mul_le_of_le_one_right
    (mul_nonneg ha.le (shortfall_bound (div_pos hc ha).le hx).1) hy.2
  linarith only [h₂,h₃]

theorem recover_shortfall (hm : Valid m) (hx : Valid X) (ha : 0 < a) (hc : 0 < C) :
    a * (∫ σ, X σ ∂μ) ≤ a * (∫ σ, shortfall (C / a) (m σ) ∂μ) +
      C * (∫ σ, m σ * X σ ∂μ) := by
  have hi := ((hm.shortfall (div_pos hc ha).le).int μ).const_mul a
  have hj := ((hm.mul hx).int μ).const_mul C
  have h := integral_mono ((hx.int μ).const_mul a) (hi.add hj)
    (fun σ => remainder ha hc (hm.2 σ).1 (hx.2 σ))
  rwa [integral_add' hi hj,integral_const_mul,integral_const_mul,integral_const_mul] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
