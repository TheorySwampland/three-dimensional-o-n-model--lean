module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget.Envelope

/-! Recenter at each doubling. The true-bond coefficient changes
by a summable amount. The older part of the corrected observable
is paid for by the extra power of the age in the allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget

open MeasureTheory NonGaussian Stress.Fixed
open Scalar (Test Bound size reference meter remove)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {r n i j k K : ℕ} {B C L U V ε : ℝ}

structure Choice (ν : ProbabilityMeasure (SpinConfiguration 2)) (U L ε : ℝ)
    (K : ℕ) : Prop where
  positive : 0 < ε
  radius : 0 < K
  contract : ε + L * ε * U ≤ 1/4
  reduce : ∀ r ≥ 2, ∀ n ≥ K*r, ∀ F : Observable, Test ν r F →
    meter ν n F = 0 → ∀ B ≥ (0:ℝ), Envelope ν r n F B →
      ∀ j, n ≤ j → j ≤ 2*n → size ν j F ≤ ε * B

theorem Eliminates.choose (h : Eliminates ν) (hU : 0 < U) (hL : 0 < L) :
    ∃ ε K, Choice ν U L ε K := by
  let ε := (1/4)/(1+L*U)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,h⟩ := h ε he
  refine ⟨ε,K,he,hK,?_,h⟩
  have hh : ε * (1+L*U) = 1/4 := div_mul_cancel₀ _ (by positivity)
  linarith only [hh]

def Stage (ν : ProbabilityMeasure (SpinConfiguration 2)) (r n i : ℕ)
    (F : Observable) (B L ε V : ℝ) : Prop :=
  |meter ν n F| + 2 * (L * ε) * B / ((i:ℝ)+1) ≤ V ∧
    Capped ν r n i (remove ν (meter ν n F) F) B

theorem Stage.remainder (h : Stage ν r n i F B L ε V)
    (hc : Choice ν U L ε K) (hν : IsFreeBoundaryState betaChi ν)
    (hT : Test ν r F) (hr : 2 ≤ r) (hn : K*r ≤ n) (hB : 0 ≤ B) :
    ∀ j, n ≤ j → j ≤ 2*n → size ν j (remove ν (meter ν n F) F) ≤ ε * price B i :=
  hc.reduce r hr n hn _ (hT.remove hr _) (by
    rw [Scalar.meter_remove hν hT.scalar.bounded,sub_self]) _
    (price_nonneg hB i) (h.2.envelope hB)

theorem Stage.change (h : Stage ν r n i F B L ε V)
    (hb : Bound ν k C U L) (hc : Choice ν U L ε K) (hν : IsFreeBoundaryState betaChi ν)
    (hT : Test ν r F) (hr : k ≤ r) (hn : K*r ≤ n) (hB : 0 ≤ B) :
    |meter ν (2*n) F - meter ν n F| ≤ L * ε * price B i := by
  have hr' := hb.threshold.trans hr
  have hnr := (Nat.le_mul_of_pos_left _ hc.radius).trans hn
  rw [← Scalar.meter_remove hν hT.scalar.bounded,mul_assoc]
  exact (hb.pair _ hr _ (by omega) _ (hT.remove hr' _)).trans
    (mul_le_mul_of_nonneg_left (h.remainder hc hν hT hr' hn hB _ (by omega) le_rfl)
      hb.test.le)

theorem Stage.advance (h : Stage ν r n i F B L ε V)
    (hb : Bound ν k C U L) (hc : Choice ν U L ε K) (hν : IsFreeBoundaryState betaChi ν)
    (hT : Test ν r F) (hr : k ≤ r) (hn : K*r ≤ n) (hB : 0 ≤ B) :
    Stage ν r (2*n) (i+1) F B L ε V := by
  have hδ := h.change hb hc hν hT hr hn hB
  have hL := hb.test
  have hε := hc.positive
  have hp := price_nonneg hB i
  constructor
  · rw [Nat.cast_add_one]
    linarith only [hδ,h.1,abs_sub_abs_le_abs_sub (meter ν (2*n) F) (meter ν n F),
      telescope (mul_pos hL hε).le hB i]
  intro j hj hj' a ha hs
  have hd := mul_le_mul hδ (hb.anchor j (hr.trans hj)) (Scalar.size_nonneg ..)
    (show 0 ≤ L * ε * price B i by positivity)
  refine (Scalar.rebase hT.scalar.bounded ν (meter ν n F) (meter ν (2*n) F) j).trans ?_
  rcases le_total n j with ht | ht
  · have hh := h.remainder hc hν hT (hb.threshold.trans hr) hn hB _ ht hj'
    refine (add_le_add hh hd).trans ?_
    rw [mul_right_comm (L*ε),← add_mul]
    exact (fresh hB hc.contract i).trans
      (le_mul_of_one_le_left (price_nonneg hB _) (weight_one a))
  have hn' := (Nat.le_mul_of_pos_left _ hc.radius).trans hn
  obtain ⟨l,hl,rfl,ho⟩ := older (show 0 < n by have := hb.threshold; omega) ht ha hs
  refine (add_le_add (h.2 _ hj ht l hl ho) hd).trans ?_
  rw [mul_right_comm (L*ε),← add_mul]
  exact earlier hB (by linarith only [hε,hc.contract]) hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget
end
