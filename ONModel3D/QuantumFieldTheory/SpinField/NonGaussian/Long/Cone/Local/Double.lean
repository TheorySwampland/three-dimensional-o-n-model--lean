module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Moment

/-! Comparison of double integrals of the crossed mark for bounded, translated and slightly enlarged windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge.Chain.Local (World Leg limitField double move lawful)
open Height.Wave (Space)
open State (Window)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t c c' : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {b φ ψ φ' ψ' χ : Point 2 → ℝ}
  {H : Point 2 → Point 2 → ℝ}


theorem double_product (hφ : ∀ X, 0 ≤ φ X) (ψ : Point 2 → ℝ) (H : Point 2 → Point 2 → ℝ) : double φ ψ H =
    ∫⁻ X, ∫⁻ Y, ENNReal.ofReal (φ X*ψ Y)*ENNReal.ofReal (H X Y) := by
  rw [double]
  refine lintegral_congr fun X => ?_
  rw [Local.mass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun Y => ?_
  rw [ENNReal.ofReal_mul (hφ X),mul_assoc]

/-- Windows below multiples of other windows. -/
theorem double_scaled (hφ : ∀ X, 0 ≤ φ X) (hφ' : ∀ X, 0 ≤ φ' X) (hψ' : ∀ X, 0 ≤ ψ' X) (hc : 0 ≤ c) (hc' : 0 ≤ c') (h₁ : ∀ X, φ' X ≤ c*φ X) (h₂ : ∀ X, ψ' X ≤ c'*ψ X) :
    double φ' ψ' H ≤ ENNReal.ofReal (c*c')*double φ ψ H := by
  rw [double_product hφ',double_product hφ,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X => ?_
  simp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun Y => ?_
  simp only
  rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg hc hc')]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  refine (mul_le_mul (h₁ X) (h₂ Y) (hψ' Y) (mul_nonneg hc (hφ X))).trans_eq ?_
  ring

/-- A small enlargement of the windows. -/
theorem double_error (hφ' : ∀ X, 0 ≤ φ' X) (hφ : ∀ X, 0 ≤ φ X) (hχ : ∀ X, 0 ≤ χ X) (mφ : Measurable φ) (mψ : Measurable ψ)
    (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2) (hψ : ∀ X, 0 ≤ ψ X) (hc : 0 ≤ c)
    (h : ∀ X Y, φ' X*ψ' Y ≤ φ X*ψ Y+c*(χ X*χ Y)) : double φ' ψ' H ≤ double φ ψ H+ENNReal.ofReal c*double χ χ H := by
  have m : Measurable fun q : Point 2 × Point 2 => ENNReal.ofReal (φ q.1*ψ q.2)*ENNReal.ofReal (H q.1 q.2) :=
    ((mφ.comp measurable_fst).mul (mψ.comp measurable_snd)).ennreal_ofReal.mul hH.ennreal_ofReal
  rw [double_product hφ',double_product hφ,double_product hχ,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left m.lintegral_prod_right']
  refine lintegral_mono fun X => ?_
  simp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have s := lintegral_add_left (μ := volume) (f := fun Y => ENNReal.ofReal (φ X*ψ Y)*ENNReal.ofReal (H X Y)) (m.comp measurable_prodMk_left)
    fun Y => ENNReal.ofReal c*(ENNReal.ofReal (χ X*χ Y)*ENNReal.ofReal (H X Y))
  refine le_trans (lintegral_mono fun Y => ?_) s.le
  simp only
  rw [← mul_assoc,← ENNReal.ofReal_mul hc,← add_mul,← ENNReal.ofReal_add (mul_nonneg (hφ X) (hψ Y)) (mul_nonneg hc (mul_nonneg (hχ X) (hχ Y)))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h X Y)) _

/-- A common translation of the marks and the legs. -/
theorem double_moved (W : World ν η 𝒰 v) (ht : 0 < t) (q : Point 2) (hb : Leg t b) (hb' : Leg t (move q b))
    (hφ : ∀ X, φ X ≠ 0 → ‖X‖ < t ∧ ‖X+q‖ < t) (hψ : ∀ X, ψ X ≠ 0 → ‖X‖ < t ∧ ‖X+q‖ < t) :
    double (fun X => φ (X-q)) (fun Y => ψ (Y-q)) ((limitField ν 𝒰 v t).n (move q b) (move q b)) = double φ ψ ((limitField ν 𝒰 v t).n b b) := by
  have hL := lawful W ht
  have h₁ := lintegral_sub_right_eq_self (μ := (volume : Measure (Point 2))) (fun X => ENNReal.ofReal (φ X)*
    Local.mass (fun Y => ψ (Y-q)) ((limitField ν 𝒰 v t).n (move q b) (move q b) (X+q))) q
  simp only [sub_add_cancel] at h₁
  rw [double,h₁,double]
  refine lintegral_congr fun X => ?_
  by_cases hX : φ X = 0
  · simp [hX]
  refine congrArg _ ?_
  have h₂ := lintegral_sub_right_eq_self (μ := (volume : Measure (Point 2))) (fun Y => ENNReal.ofReal (ψ Y)*
    ENNReal.ofReal ((limitField ν 𝒰 v t).n (move q b) (move q b) (X+q) (Y+q))) q
  simp only [sub_add_cancel] at h₂
  rw [Local.mass,h₂,Local.mass]
  refine lintegral_congr fun Y => ?_
  by_cases hY : ψ Y = 0
  · simp [hY]
  rw [hL.move_n b b X Y q hb hb hb' hb' (hφ X hX).1 (hψ Y hY).1 (hφ X hX).2 (hψ Y hY).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
