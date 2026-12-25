module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Logic.Function.DependsOn

/-! Two functions which read complementary sets of sites are independent under a product
measure, and a permutation of the sites preserves the product measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory

variable {V X : Type} [Fintype V] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem integral_split (p : V → Prop) {f g : (V → X) → ℝ} (hf : DependsOn f {v | p v})
    (hg : DependsOn g {v | ¬ p v}) :
    (∫ σ, f σ * g σ ∂Measure.pi fun _ => μ) =
      (∫ σ, f σ ∂Measure.pi fun _ => μ) * ∫ σ, g σ ∂Measure.pi fun _ => μ := by
  classical
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  let U := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => X) p
  have hU : MeasurePreserving U (Measure.pi fun _ => μ)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : V => μ) p
  let F (a : {v // p v} → X) := f (U.symm (a, fun _ => x))
  let G (b : {v // ¬ p v} → X) := g (U.symm (fun _ => x, b))
  have hs (a : {v // p v} → X) (b : {v // ¬ p v} → X) (v : V) :
      U.symm (a, b) v = if h : p v then a ⟨v, h⟩ else b ⟨v, h⟩ := rfl
  have hF (σ : V → X) : F (U σ).1 = f σ := hf fun v hv => by
    have hv : p v := hv
    rw [hs, dite_eq_left hv]
    rfl
  have hG (σ : V → X) : G (U σ).2 = g σ := hg fun v hv => by
    have hv : ¬ p v := hv
    rw [hs, dite_eq_right hv]
    rfl
  have h1 := hU.integral_comp' fun z => F z.1 * G z.2
  have h2 := hU.integral_comp' fun z => F z.1 * 1
  have h3 := hU.integral_comp' fun z => 1 * G z.2
  rw [integral_prod_mul] at h1
  rw [integral_prod_mul F fun _ => 1] at h2
  rw [integral_prod_mul (fun _ => 1) G] at h3
  simp only [hF, hG, integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h1 h2 h3
  rw [h1, h2, h3]

theorem integral_reindex (e : V ≃ V) (f : (V → X) → ℝ) :
    (∫ σ, f (σ ∘ e) ∂Measure.pi fun _ => μ) = ∫ σ, f σ ∂Measure.pi fun _ => μ := by
  have h := measurePreserving_piCongrLeft (fun _ : V => μ) e.symm
  refine Eq.trans ?_ (h.integral_comp' f)
  refine integral_congr_ae (.of_forall fun σ => congrArg f (funext fun v => ?_))
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => X) e.symm σ (e v)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
