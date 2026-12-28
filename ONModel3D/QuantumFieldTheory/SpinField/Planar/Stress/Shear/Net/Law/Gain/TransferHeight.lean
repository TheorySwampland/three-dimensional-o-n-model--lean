module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Mean

/-! Passing an absolute first-moment estimate through the lattice
limit. The intermediate bound holds at every phase and orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain

variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {P : Measure A} {Q : Measure B} {R : Measure C} {E : ℝ}

theorem height_limit {f : ℕ → C → ℝ} {g : C → ℝ}
    (hpos : ∀ j x, 0 ≤ f j x)
    (hi : ∀ᶠ j in atTop, Integrable (f j) R ∧ (∫ x, f j x ∂R) ≤ E)
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    (∫⁻ x, ‖g x‖ₑ ∂R) ≤ ENNReal.ofReal E := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hi
  have hu (j : ℕ) := hN (j+N) (Nat.le_add_left _ _)
  have hf := lintegral_liminf_le' (μ := R) (u := atTop)
    (f := fun j x => ‖f (j+N) x‖ₑ) (fun j => (hu j).1.aestronglyMeasurable.eNorm)
  refine le_trans (lintegral_congr_ae ?_).le (hf.trans ?_)
  · filter_upwards with x
    exact ((ht x).comp (tendsto_add_atTop_nat N)).eNorm.liminf_eq.symm
  refine liminf_le_of_frequently_le' (.of_forall ?_)
  intro j
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hu j).1]
  simp only [Real.norm_eq_abs,abs_of_nonneg (hpos _ _)]
  exact ENNReal.ofReal_le_ofReal (hu j).2

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

private theorem product_bound {f : A × B → ENNReal} {s : ENNReal}
    (hf : Measurable f) (h : ∀ a, (∫⁻ b, f (a,b) ∂Q) ≤ s) :
    (∫⁻ x, f x ∂P.prod Q) ≤ s := by
  rw [lintegral_prod _ hf.aemeasurable]
  refine (lintegral_mono (μ := P) (g := fun _ => s) ?_).trans_eq (by simp)
  exact h

theorem public_bound {g : A × B × C → ℝ} (hg : Measurable g) (he : 0 ≤ E)
    (hpos : ∀ t, 0 ≤ g t) (h : ∀ x y, (∫⁻ z, ‖g (x,y,z)‖ₑ ∂R) ≤ ENNReal.ofReal E) :
    Integrable g (P.prod (Q.prod R)) ∧ (∫ t, g t ∂P.prod (Q.prod R)) ≤ E := by
  have hb : (∫⁻ t, ‖g t‖ₑ ∂P.prod (Q.prod R)) ≤ ENNReal.ofReal E :=
    product_bound (P := P) (Q := Q.prod R) hg.eNorm fun x =>
      product_bound (P := Q) (Q := R) (hg.eNorm.comp (measurable_prodMk_left (x := x))) (h x)
  have hi : Integrable g (P.prod (Q.prod R)) :=
    ⟨hg.aestronglyMeasurable,hb.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi] at hb
  simp only [Real.norm_eq_abs,abs_of_nonneg (hpos _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff he).mp hb

theorem Mean.of_height {μ : FieldLaw 2} {X : A × B × C → Field 2 → ℝ}
    (hm : Measurable X.uncurry) (hi : ∀ t, Integrable (X t) μ.toMeasure)
    (he : 0 ≤ E)
    (h : ∀ x y, ∃ f : ℕ → C → ℝ, (∀ j z, 0 ≤ f j z) ∧
      (∀ᶠ j in atTop, Integrable (f j) R ∧ (∫ z, f j z ∂R) ≤ E) ∧
      ∀ z, Tendsto (fun j => f j z) atTop (𝓝 (∫ ω, |X (x,y,z) ω| ∂μ.toMeasure))) :
    Mean (P.prod (Q.prod R)) μ X E := by
  refine ⟨fun t ω => |X t ω|,fun _ _ => le_rfl,fun t => (hi t).abs,?_⟩
  have hx : Measurable (fun t => ∫ ω, |X t ω| ∂μ.toMeasure) :=
    (hm.abs.stronglyMeasurable.integral_prod_right' (ν := μ.toMeasure)).measurable
  refine public_bound hx he (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro x y
  obtain ⟨f,hf,hg,ht⟩ := h x y
  exact height_limit hf hg ht

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
