module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus.Variation

/-! Weighted regression on the report retains both the pairing and the second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus

open MeasureTheory ProbabilityTheory
open Stress.Fixed.Gap.Report

private theorem one_test {Y : Type} [MeasurableSpace Y] : Test (fun _ : Y => (1:ℝ)) 1 :=
  ⟨measurable_const,fun _ => abs_one.le⟩

theorem square_test {Y : Type} [MeasurableSpace Y] {w : Y → ℝ} (hw : Test w 1) :
    Test (fun y => w y ^ 2) 1 := by
  simpa only [pow_two,mul_one] using hw.mul hw

private theorem weighted_abs {V : Type} [MeasurableSpace V] {P : Measure V} [IsFiniteMeasure P]
    {g H : V → ℝ} {D : ℝ} (hg : Test g D) (hn : ∀ v, 0 ≤ g v) (hH : Test H 1) :
    |∫ v, g v*H v ∂P| ≤ ∫ v, g v ∂P := by
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hg.contract hH).integrable P).abs (hg.integrable P) fun v => ?_)
  rw [abs_mul,abs_of_nonneg (hn v)]
  exact mul_le_of_le_one_right (hn v) (hH.2 v)

private theorem weighted_square {V : Type} [MeasurableSpace V]
    {P : Measure V} [IsFiniteMeasure P] {g H : V → ℝ} {D c : ℝ}
    (hg : Test g D) (hn : ∀ v, 0 ≤ g v) (hH : Test H 1)
    (hc : (∫ v, g v*H v ∂P) = (∫ v, g v ∂P)*c) :
    (∫ v, g v ∂P)*c^2 ≤ ∫ v, g v*H v^2 ∂P := by
  have i₁ := (hg.contract (square_test hH)).integrable P
  have i₂ := ((hg.contract hH).integrable P).const_mul (2*c)
  have i₃ := (hg.integrable P).const_mul (c^2)
  have hi : 0 ≤ ∫ v, (g v*H v^2-(2*c)*(g v*H v))+c^2*g v ∂P :=
    integral_nonneg fun v => by
      have he : (g v*H v^2-(2*c)*(g v*H v))+c^2*g v = g v*(H v-c)^2 := by ring
      rw [he]
      exact mul_nonneg (hn v) (sq_nonneg _)
  change 0 ≤ ∫ v, (((fun v => g v*H v^2) - fun v => (2*c)*(g v*H v)) v) + c^2*g v ∂P at hi
  rw [integral_add (i₁.sub i₂) i₃] at hi
  simp only [Pi.sub_apply] at hi
  rw [integral_sub i₁ i₂,integral_const_mul,integral_const_mul,hc] at hi
  linarith only [hi]

theorem mean_square {Y : Type} [MeasurableSpace Y] (P : Measure Y)
    [IsProbabilityMeasure P] {w : Y → ℝ} (hw : Test w 1) :
    (∫ y, w y ∂P)^2 ≤ ∫ y, w y^2 ∂P := by
  have h := weighted_square (P := P) (g := fun _ => 1) (c := ∫ y, w y ∂P)
    one_test (fun _ => zero_le_one) hw
    (by simp only [one_mul,integral_const,probReal_univ,one_smul])
  simpa only [one_mul,integral_const,probReal_univ,one_smul] using h

variable {Ω U V Y : Type} [MeasurableSpace Ω] [MeasurableSpace U]
  [MeasurableSpace V] [MeasurableSpace Y] [StandardBorelSpace U] [StandardBorelSpace V]
  [Nonempty U] [Nonempty V] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {u : Ω → U} {v : Ω → V} {R : Ω → Y}

theorem project (hu : Measurable u) (hv : Measurable v) (hR : Measurable R)
    {f f₀ : U → ℝ} {g H : V → ℝ} {A C D : ℝ}
    (hf : Test f A) (hf₀ : Test f₀ C) (hfpos : ∀ u, 0 ≤ f₀ u)
    (hg : Test g D) (hgpos : ∀ v, 0 ≤ g v) (hH : Test H 1) :
    ∃ w : Y → ℝ, Test w 1 ∧
      |(∫ ω, f (u ω)*g (v ω)*H (v ω) ∂μ) -
          (∫ ω, f (u ω)*g (v ω)*w (R ω) ∂μ)| ≤ 4*(A*D)*error μ u v R ∧
      (∫ ω, f₀ (u ω)*g (v ω)*w (R ω)^2 ∂μ) ≤
        (∫ ω, f₀ (u ω)*g (v ω)*H (v ω)^2 ∂μ) + 4*(C*D)*error μ u v R := by
  let κ := condDistrib v R μ
  let a := fun y => ∫ b, g b ∂κ y
  let b := fun y => ∫ z, g z*H z ∂κ y
  let w := fun y => b y/a y
  have ha (y : Y) : 0 ≤ a y := integral_nonneg hgpos
  have hab (y : Y) : |b y| ≤ a y := weighted_abs hg hgpos hH
  have hw : Test w 1 := by
    refine ⟨(hg.contract hH |>.averaged κ).1.div (hg.averaged κ).1,fun y => ?_⟩
    by_cases h : a y = 0
    · simp [w,h]
    · have hpa := lt_of_le_of_ne (ha y) (Ne.symm h)
      exact (abs_div (b y) (a y)).trans_le (by rw [abs_of_nonneg (ha y),div_le_one hpa]; exact hab y)
  have hreg (y : Y) : b y = a y*w y := by
    by_cases h : a y = 0
    · have hz : b y = 0 := abs_nonpos_iff.mp ((hab y).trans_eq h)
      simp [h,hz]
    · dsimp only [w]
      rw [mul_comm,div_mul_cancel₀ _ h]
  have hproxy : productMean μ u v R f (fun z => g z*H z) (fun _ => 1) =
      productMean μ u v R f g w := by
    unfold productMean
    refine integral_congr_ae (.of_forall fun y => ?_)
    change (∫ a, f a ∂condDistrib u R μ y)*b y*1 =
      (∫ a, f a ∂condDistrib u R μ y)*a y*w y
    rw [hreg y,mul_one,mul_assoc]
  have hm₀ := (hf₀.averaged (condDistrib u R μ)).mul (hg.averaged κ)
  have hQ := (hm₀.mul (square_test hw)).integrable (μ.map R)
  have hm₁ := (hf₀.averaged (condDistrib u R μ)).mul ((hg.contract (square_test hH)).averaged κ)
  have hP := (hm₁.mul (one_test (Y := Y))).integrable (μ.map R)
  have hle : productMean μ u v R f₀ g (fun y => w y^2) ≤
      productMean μ u v R f₀ (fun z => g z*H z^2) (fun _ => 1) := by
    unfold productMean
    exact integral_mono hQ hP (fun y => by
      have he := weighted_square hg hgpos hH (hreg y)
      rw [mul_assoc,mul_one]
      exact mul_le_mul_of_nonneg_left he (integral_nonneg hfpos))
  have h₁ := product_error (μ := μ) hu hv hR hf (hg.contract hH) (one_test (Y := Y))
  have h₂ := product_error (μ := μ) hu hv hR hf hg hw
  have h₃ := product_error (μ := μ) hu hv hR hf₀ hg (square_test hw)
  have h₄ := product_error (μ := μ) hu hv hR hf₀ (hg.contract (square_test hH)) (one_test (Y := Y))
  simp only [mul_one,← mul_assoc] at h₁ h₄
  rw [hproxy] at h₁
  refine ⟨w,hw,?_,?_⟩
  · have htriangle (a b c : ℝ) : |a-b| ≤ |a-c|+|b-c| := by
      rw [abs_sub_comm b c]
      exact abs_sub_le _ _ _
    exact (htriangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  · linarith only [(abs_le.mp h₃).2,(abs_le.mp h₄).1,hle]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus
