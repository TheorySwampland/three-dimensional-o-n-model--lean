module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Amplify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Restrict

/-! One condition on the true charge-two susceptibility suffices
for both strict relative powers of the magnetic susceptibility.
The lower bound uses the two logarithmic envelopes. The upper bound
uses the fourth deficit and the gain in the spectral loss. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian Threshold Budget
open IntegerCharge.Growth.History (State mass)

variable {ν : State} {δ A p q : ℝ}

theorem lower_of_charge_history (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hδ' : δ < 3) (hA : 1 ≤ A)
    (hg : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, Charge.Regular (boxSum ν) ((3+δ)/2) C R := by
  obtain ⟨K,hK,h⟩ := ordinary_of_charge hν hδ hδ' hA
  obtain ⟨m,hm⟩ := eventually_atTop.mp hg
  let p := (3+δ)/2
  have hp : 0 < p := by unfold p; positivity
  apply lower_of_dyadic hν hp.le (D := max (Real.logb 2 K) (p * m))
  intro i j hij
  rcases le_total m j with hj|hj
  · have he : Charge.Regular (boxSum ν) (-(-p)) K (2^j) := by
      rw [neg_neg]
      exact h j (hm j hj)
    have ht := Long.Range.regular_log (boxSum_pos hν) hK he hij
    change mass ν i - mass ν j ≤ Real.logb 2 K + -p * ((j : ℝ)-i) at ht
    linarith only [ht,le_max_left (Real.logb 2 K) (p*m)]
  · have he : (j : ℝ) - i ≤ m :=
      (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hj)
    have ht : mass ν i ≤ mass ν j :=
      dyadicLog_mono (boxSum_pos hν) (boxSum_mono hν) hij
    exact (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left he hp.le).trans
      (le_max_right ..))).trans (sub_nonneg.mpr ht)

private theorem weaken {f : ℕ → ℝ} (hf : ∀ R, 0 < f R) (hA : 0 < A)
    (hle : q ≤ p) {R : ℕ} (h : Charge.Regular f p A R) :
    Charge.Regular f q A R := by
  intro r hr hrR
  have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  exact (h r hr hrR).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (div_pos hx hy) ((div_le_one hy).mpr
      (Nat.cast_le.mpr hrR)) hle) hA.le) (hf R).le)

theorem both_of_charge_history (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hg : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ η B C : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 0 < B ∧ 0 < C ∧
      (∀ R : ℕ, Charge.Regular (boxSum ν) (3/2+η) B R) ∧
      ∀ r R : ℕ, 1 ≤ r → r ≤ R → boxSum ν R / boxSum ν r ≤ C * ((R : ℝ)/r)^(2-η) := by
  obtain ⟨ε,C,hε,_,hC,hu⟩ := upper_of_charge_history hν hδ hA hg
  let d := min δ (1/4)
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hd' : d ≤ 1/4 := min_le_right ..
  have ht := hg.mono fun _ h => weaken (Charge.mass_pos hν) (zero_lt_one.trans_le hA)
    (show d ≤ δ from min_le_left ..) h
  obtain ⟨B,hB,hl⟩ := lower_of_charge_history hν hd (by linarith only [hd']) hA ht
  let η := min (d/2) ε
  have he : η ≤ ε := min_le_right ..
  have hs : η ≤ d/2 := min_le_left ..
  refine ⟨η,B,C,lt_min (half_pos hd) hε,by linarith only [hd',hs],hB,hC,?_,?_⟩
  · exact fun R => weaken (boxSum_pos hν) hB (by linarith only [hs]) (hl R)
  · intro r R hr hrR
    have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
    exact (hu r R hr hrR).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ((one_le_div hx).mpr (Nat.cast_le.mpr hrR))
        (sub_le_sub_left he 2)) hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
