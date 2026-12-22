module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Result

/-! The reverse residence comparison on the free state. Each fixed
multiplier uses an actual escaping sequence and an odd order of marks.
No extra shell law is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open Filter MeasureTheory Long.Range Threshold Budget
open ResidencePower (Remote SeparatedBound extent)
open NearLeg (budget budget_pos budget_regular width width_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {b : ℕ → Site} {P : Site → ℝ} {σ C : ℝ} {m : ℕ}

theorem separated_free (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (hb : Remote ν b)
    (hσ : 0 ≤ σ) (hσ' : σ < 3) (hC : 0 < C) (B : ℕ) (hm : Odd m) :
    SeparatedBound ν b B m σ C := by
  obtain ⟨U,hU,hu⟩ := NearLeg.visit_bound hν hP hσ hσ'
  let W := U+2
  have hw : 1 < W := by unfold W; linarith only [hU]
  have hk (i : ℕ) : P (site i) < W * width ν σ i := (hu i).trans_lt
    (mul_lt_mul_of_pos_right (by unfold W; linarith) (width_pos hν σ i))
  obtain ⟨K,hK,h⟩ := NearLeg.separated_charge hν hσ m (extent B)
  have hp : 0 < W := zero_lt_one.trans hw
  apply ResidencePower.separated_of_charge hν hm hσ
  refine ⟨K*C^m*W,by positivity,Eventually.of_forall fun i hi => ?_⟩
  filter_upwards [NearLeg.shell_input hν hP hb hw hk B i] with n hn
  intro l hl hd X Y hu hv hs hf
  have hg := twoPoint_pos hν (b n)
  refine (h hn l hl hd X Y hu hv hs hf).trans ?_
  have ht := pow_le_pow_left₀ (budget_pos hν σ i).le (budget_regular hi) m
  rw [mul_pow] at ht
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hK.le)
      (show 0 ≤ ((l:ℝ)^(-σ))^m by positivity)) (mul_pos hp hg).le).trans_eq (by ring)

theorem free (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    (∀ C : ℝ, Shell (amplitude ν) (axial ν) (boxSum ν) ρ C) ∧
      (ArmLoss.Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P) →
        ∀ p : ℝ, 0 < p → 4 - 3*p/2 < ρ →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in atTop, IsRecord (dyadicLog (boxSum ν)) p v →
          Charge.Regular (amplitude ν) (-ρ) C (2^v)) := by
  let σ := (ρ+3)/2
  have hs : ρ < σ := by unfold σ; linarith
  have hu : σ < 3 := by unfold σ; linarith
  have hn := hρ.trans hs.le
  obtain ⟨b,hb⟩ := ResidencePower.exists_remote hν
  obtain ⟨m,hm,h₃,_,hg⟩ := NearLeg.exists_order hu 1
  refine of_separated hν hP hρ hs hu (NearLeg.axial_bound hν hn hu) ?_
  exact (Eventually.of_forall fun B =>
    ⟨b,m,hb,h₃,hg,separated_free hν hP hb hn hu (by positivity) B hm⟩).frequently

theorem shell_free (hν : IsFreeBoundaryState betaChi ν)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (C : ℝ) :
    Shell (amplitude ν) (axial ν) (boxSum ν) ρ C := by
  obtain ⟨P,hP⟩ := Bridge.Arm.exists_visit
  exact (free hν hP hρ hρ').1 C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
end
