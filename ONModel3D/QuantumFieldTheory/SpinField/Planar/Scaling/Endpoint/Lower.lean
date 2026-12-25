module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Gradient

/-! The lower endpoint of os/reflection.md (7). A putative dyadic
slope strictly below three halves bounds the amplitude at every radius.
The mirror inequality then bounds it away from zero, a contradiction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Filter MeasureTheory NonGaussian
open NonGaussian.Threshold (boxSum_mono boxSum_pos)
open NonGaussian.Budget (dyadicLog)
open NonGaussian.Bridge.Prediction (Side)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Endpoint

theorem lower_of_bounded (hν : IsFreeBoundaryState betaChi ν) (hf : FoldBound ν)
    {A : ℝ} (hX : ∀ r : ℕ, 0 < r → boxSum ν r ≤ A * power r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℕ in atTop, c ≤ boxSum ν r / power r := by
  obtain ⟨B,hB,hg⟩ := axial_decay hν hX
  obtain ⟨K,hK,h⟩ := face_bound hν hB hg
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨1 / (C * 6 * K),by positivity,?_⟩
  filter_upwards [hf,eventually_ge_atTop 16] with r hr hr'
  rw [div_le_iff₀' (by positivity)]
  refine hr.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (s := Finset.univ) (fun e _ => h r hr' e)) hC.le).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card Side = 6 by decide]
  push_cast
  ring

theorem not_vanishing_amplitude (hν : IsFreeBoundaryState betaChi ν) (hf : FoldBound ν) :
    ¬ Tendsto (fun n : ℕ => dyadicLog (boxSum ν) n - 3 / 2 * (n:ℝ)) atTop atBot := by
  intro ht
  obtain ⟨D,hD⟩ := bddAbove_range_of_tendsto_atTop_atBot ht
  have hX (r : ℕ) (hr : 0 < r) : boxSum ν r ≤ (2 : ℝ)^(D+3/2) * power r := by
    rw [← div_le_iff₀ (power_pos hr),power_eq hr,← Real.logb_le_iff_le_rpow one_lt_two
      (div_pos (boxSum_pos hν _) (by positivity))]
    exact (Budget.logb_div_le_dyadicLog_clog (boxSum_pos hν) (boxSum_mono hν)
      (by norm_num : (0:ℝ) ≤ 3/2) hr).trans
      (add_le_add (hD (Set.mem_range_self (Nat.clog 2 r))) le_rfl)
  obtain ⟨c,hc,h⟩ := lower_of_bounded hν hf hX
  obtain ⟨n,hn,hl⟩ := ((ht.eventually (eventually_lt_atBot (Real.logb 2 c))).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually h)).exists
  rw [power_eq (by positivity),Nat.cast_pow,Nat.cast_two] at hl
  have he := Real.logb_le_logb_of_le one_lt_two hc hl
  rw [Budget.logb_div_dyadic_rpow (boxSum_pos hν)] at he
  exact hn.not_ge he

end Endpoint

/-- Arbitrarily large dyadic radii suffice for the weak upper bound
on the field dimension. No assertion about a strict power gain is needed. -/
theorem frequently_lower_of_fold (hν : IsFreeBoundaryState betaChi ν)
    (hf : Endpoint.FoldBound ν) {q : ℝ} (hq : q < 3/2) :
    ∃ᶠ n : ℕ in atTop, q * (n:ℝ) ≤ dyadicLog (boxSum ν) n := by
  by_contra h
  apply Endpoint.not_vanishing_amplitude hν hf
  refine tendsto_atBot_mono' _ ?_
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr hq))
  filter_upwards [not_frequently.mp h] with n hn
  rw [sub_mul]
  exact sub_le_sub (lt_of_not_ge hn).le le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
