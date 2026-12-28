module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Split

/-!
# A bounded report test for a signed exterior measurement

After disintegration we choose the sign of the inner and exterior
mixed conditional mean. The price for replacing the exterior test
is four times the product bound times the report error in the
supremum-over-events convention.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {Ω E U V Y : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Y]
    {μ ν : Measure Ω} {A B : ℝ}

open scoped ProbabilityTheory

variable [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
    {f : U → ℝ} {g H : V → ℝ} {x : Ω → U} {z : Ω → V} {R : Ω → Y}

/-- Conditional joint law compared with the product of its two marginals. -/
def error (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → U) (z : Ω → V) (R : Ω → Y) :
    ℝ :=
  let P := condDistrib (fun a => (x a, z a)) R μ
  let L := condDistrib x R μ
  let M := condDistrib z R μ
  ∫ y, tvDist (P y) ((L y).prod (M y)) / 2 ∂μ.map R

theorem extract [IsProbabilityMeasure μ] (hx : Measurable x) (hz : Measurable z)
    (hr : Measurable R) (hf : Test f A) (hg : Test g B) (hpos : ∀ v, 0 ≤ g v) (hH : Test H 1) :
    ∃ w : Y → ℝ, Test w 1 ∧
      |∫ a, f (x a) * (g (z a) * H (z a)) ∂μ| ≤
        (∫ a, f (x a) * g (z a) * w (R a) ∂μ) + 4 * (A * B) * error μ x z R := by
  let P := condDistrib (fun a => (x a, z a)) R μ
  let L := condDistrib x R μ
  let M := condDistrib z R μ
  let P' := L ×ₖ M
  let ξ := μ.map R
  let F := fun y => ∫ v, f v.1 * g v.2 ∂P y
  let G := fun y => ∫ v, f v.1 * (g v.2 * H v.2) ∂P y
  let w : Y → ℝ := fun y => if 0 ≤ F y then 1 else -1
  have hF : Test F (A * B) := (hf.paired hg).averaged P
  have hG : Test G (A * B) := (hf.paired (hg.contract hH)).averaged P
  have hw : Test w 1 := by
    refine ⟨Measurable.ite (measurableSet_le measurable_const hF.1)
      measurable_const measurable_const, fun y => ?_⟩
    dsimp only [w]
    split <;> simp
  have hsgn (y) : F y * w y = |F y| := by
    dsimp only [w]
    split
    · rw [mul_one, abs_of_nonneg (by assumption)]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge (by assumption))]
  have hone : Test (fun _ : Y => (1 : ℝ)) 1 :=
    ⟨measurable_const, fun _ => abs_one.le⟩
  have hfg : (∫ a, f (x a) * (g (z a) * H (z a)) ∂μ) = ∫ y, G y ∂ξ := by
    simpa only [mul_one] using!
      disintegrate (μ := μ) (hx.prodMk hz) hr (hf.paired (hg.contract hH)) hone
  have hfw : (∫ a, f (x a) * g (z a) * w (R a) ∂μ) = ∫ y, |F y| ∂ξ := by
    simp_rw [← hsgn]
    exact disintegrate (hx.prodMk hz) hr (hf.paired hg) hw
  have htv := variation_test P P'
  have hdist : error μ x z R = (∫ y, tvDist (P y) (P' y) ∂ξ) / 2 := by
    simp only [error, P, P', L, M, Kernel.prod_apply, ξ, integral_div]
  refine ⟨w, hw, ?_⟩
  rw [hfg, hfw, hdist]
  refine abs_integral_le_integral_abs.trans ?_
  have he (y) : |G y| ≤ |F y| + 2 * (A * B) * tvDist (P y) (P' y) := by
    rw [show P' y = (L y).prod (M y) from Kernel.prod_apply _ _ _]
    exact split _ _ _ hf hg hpos hH
  refine (integral_mono (hG.integrable ξ).abs
    ((hF.integrable ξ).abs.add ((htv.integrable ξ).const_mul (2 * (A * B)))) he).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hF.integrable ξ).abs ((htv.integrable ξ).const_mul _), integral_const_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
