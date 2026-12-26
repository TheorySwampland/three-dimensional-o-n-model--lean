module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Probe
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar variational bound for the signed linear statistic. Only
the actual law must live in the compact box. The exponential moment is
taken on the whole reference space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open MeasureTheory InformationTheory Leaf
open Five.Change (Relative Moment)

variable {Ω : Type*} [MeasurableSpace Ω] {ν μ : Measure Ω} {B : ℝ}

def Entropy (ν μ : Measure Ω) (B : ℝ) : Prop :=
  ∀ {F U : Ω → ℝ}, Moment μ F 0 → Integrable U ν → U ≤ᵐ[ν] F → (∫ ω, U ω ∂ν) ≤ B

theorem entropy_relative [IsProbabilityMeasure ν] {ρ : Ω → ℝ} (hρ : Relative ν μ ρ)
    (hle : (∫ ω, Real.log (ρ ω) ∂ν) ≤ B) : Entropy ν μ B := by
  intro F U hF hU h
  have he := hρ.variation hF hU h
  rw [zero_add] at he
  exact he.trans hle

theorem entropy_kl [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hkl : klDiv ν μ ≠ ⊤) (hle : (klDiv ν μ).toReal ≤ B) : Entropy ν μ B := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp hkl
  rw [toReal_klDiv ha hi, probReal_univ, probReal_univ, add_sub_cancel_right] at hle
  exact entropy_relative (Relative.of_ac ha hi) hle

variable {E : Type} [Fintype E] {s y : ℝ}

theorem expense_le (hs : 0 < s) (hy : 0 < y) (hy' : y < 1/4)
    {T : Side E → ℝ} (ht : ∀ i, T i ∈ Set.Icc (1/2:ℝ) 2) :
    expense s y T ≤ 64 * (Fintype.card (Side E) : ℝ) * y^2 / s := by
  have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |4*y| ≤ 1 from abs_le.mpr ⟨by linarith,by linarith⟩))).2
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |-4*y| ≤ 1 from abs_le.mpr ⟨by linarith,by linarith⟩))).2
  have h3 : Real.exp (4*y) + Real.exp (-4*y) - 2 ≤ 32*y^2 := by linarith only [h1,h2]
  have h4 : (∑ i, T i ^ 2) ≤ Fintype.card (Side E) * (4:ℝ) := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => by nlinarith only [(ht i).1,(ht i).2]
  unfold expense
  refine (mul_le_mul (div_le_div_of_nonneg_right h3 (by positivity)) h4
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem tested [IsProbabilityMeasure ν] {T : Ω → Side E → ℝ}
    (he : Entropy ν μ B) (hs : 0 < s) (hy : 0 < y) (hy' : y < 1/4)
    (ht : ∀ᵐ ω ∂ν, ∀ i, T ω i ∈ Set.Icc (1/2:ℝ) 2)
    {Z : Ω → ℝ} (hi : Integrable Z ν)
    (hm : Moment μ (fun ω => (y * Z ω - expense s y (T ω))/3) 0) :
    y * (∫ ω, Z ω ∂ν) ≤ 3 * B + 64 * (Fintype.card (Side E) : ℝ) * y^2 / s := by
  let A := 64 * (Fintype.card (Side E) : ℝ) * y^2 / s
  have hu : Integrable (fun ω => (y * Z ω - A)/3) ν :=
    ((hi.const_mul y).sub' (integrable_const A)).div_const _
  have hb := he hm hu (ht.mono fun ω hω =>
    div_le_div_of_nonneg_right (sub_le_sub_left (expense_le hs hy hy' hω) _) (by norm_num))
  rw [integral_div, integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hb
  unfold A at hb
  linarith only [hb]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
