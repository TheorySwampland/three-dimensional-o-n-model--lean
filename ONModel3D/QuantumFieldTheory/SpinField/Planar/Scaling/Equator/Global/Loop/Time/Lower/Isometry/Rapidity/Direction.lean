module

public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic

/-! A bounded range of rapidities suffices to recover a Euclidean
directional bound with a prescribed relative loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

theorem direction {η : ℝ} (hη : 0 < η) :
    ∃ ε A : ℝ, 0 < ε ∧ ε < 1 ∧ 1 < A ∧
      ∀ E p q : ℝ, 0 ≤ E →
        (∀ a : ℝ, |a| ≤ A →
          (1-ε)*((1-ε)*|q|) ≤ E*Real.cosh a - p*Real.sinh a) →
        Real.sqrt (p^2+q^2) ≤ (1+η)*E := by
  have hη₁ : 0 < 1+η := by linarith only [hη]
  let t := 1 / (1+η)
  have ht₀ : 0 < t := div_pos zero_lt_one hη₁
  have ht₁ : t < 1 := (div_lt_one hη₁).2 (by linarith only [hη])
  let ε := (1-t)/2
  let M := max |Real.artanh (-t)| |Real.artanh t|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨ε,2+M,?_,?_,by linarith only [hM],?_⟩
  · dsimp [ε]
    linarith only [ht₁]
  · dsimp [ε]
    linarith only [ht₀]
  intro E p q hE h
  let N := Real.sqrt (p^2+q^2)
  have hN₀ : 0 ≤ N := Real.sqrt_nonneg _
  have hN₂ : N^2 = p^2+q^2 := Real.sq_sqrt (by positivity)
  change N ≤ _
  rcases hN₀.eq_or_lt with hN | hN
  · rw [← hN]
    exact mul_nonneg hη₁.le hE
  let x := p/N
  let y := |q|/N
  have hy : 0 ≤ y := div_nonneg (abs_nonneg _) hN.le
  have hxy : x^2+y^2 = 1 := by
    dsimp [x,y]
    rw [div_pow,div_pow,sq_abs,← add_div,← hN₂,div_self (pow_ne_zero 2 hN.ne')]
  have hx : |x| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,one_pow]
    linarith only [hxy,sq_nonneg y]
  let r := t*x
  have hr : |r| ≤ t := by
    dsimp only [r]
    rw [abs_mul,abs_of_nonneg ht₀.le]
    exact mul_le_of_le_one_right ht₀.le hx
  have hrx : |r| ≤ |x| := by
    dsimp only [r]
    rw [abs_mul,abs_of_nonneg ht₀.le]
    exact mul_le_of_le_one_left (abs_nonneg _) ht₁.le
  have hrt := abs_le.mp hr
  have hr₁ : |r| < 1 := hr.trans_lt ht₁
  have hmem : r ∈ Set.Ioo (-1) 1 := ⟨(neg_lt_neg ht₁).trans_le hrt.1,hrt.2.trans_lt ht₁⟩
  have ha : |Real.artanh r| ≤ 2+M := by
    have hl := Real.artanh_le_artanh (neg_lt_neg ht₁) hmem.2 hrt.1
    have hu := Real.artanh_le_artanh hmem.1 ht₁ hrt.2
    have hL : |Real.artanh (-t)| ≤ M := le_max_left _ _
    have hU : |Real.artanh t| ≤ M := le_max_right _ _
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [hl,hL,neg_abs_le (Real.artanh (-t))]
    · linarith only [hu,hU,le_abs_self (Real.artanh t)]
  have hr₂ : r^2 ≤ x^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hrx
  have hR₀ : 0 < 1-r^2 := by
    have hs := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr hr₁
    simpa only [sq_abs,one_pow,sub_pos] using hs
  let R := Real.sqrt (1-r^2)
  have hR : 0 < R := Real.sqrt_pos.mpr hR₀
  have hyR : y ≤ R := by
    apply (sq_le_sq₀ hy hR.le).mp
    rw [show R^2 = 1-r^2 from Real.sq_sqrt hR₀.le]
    linarith only [hxy,hr₂]
  have hh := h (Real.artanh r) ha
  rw [Real.cosh_artanh hmem,Real.sinh_artanh hmem] at hh
  change (1-ε)*((1-ε)*|q|) ≤ E*(1/R)-p*(r/R) at hh
  have hpay : (1-ε)*((1-ε)*|q|)*R ≤ E-p*r := by
    have hm := mul_le_mul_of_nonneg_right hh hR.le
    convert hm using 1
    field_simp [hR.ne']
  have hk : t ≤ (1-ε)*(1-ε) := by
    dsimp only [ε]
    nlinarith only [sq_nonneg (1-t)]
  have hq : t*|q| ≤ (1-ε)*((1-ε)*|q|) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  have hqR := (mul_le_mul_of_nonneg_left hyR (mul_nonneg ht₀.le (abs_nonneg q))).trans
    (mul_le_mul_of_nonneg_right hq hR.le)
  have hsum : p*r+t*|q| * y = t*N := calc
    _ = t*((p^2+|q|^2)/N) := by dsimp [r,x,y]; ring
    _ = t*N := by rw [sq_abs,← hN₂,pow_two,mul_div_cancel_right₀ _ hN.ne']
  have hEt : t*N ≤ E := by linarith only [hpay,hqR,hsum]
  have hdiv : N/(1+η) ≤ E := by simpa only [t,one_div_mul_eq_div] using hEt
  exact ((div_le_iff₀ hη₁).mp hdiv).trans_eq (mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
