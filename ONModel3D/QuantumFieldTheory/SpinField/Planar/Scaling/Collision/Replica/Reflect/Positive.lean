module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Form
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Product

/-! The single-copy reflection inequality applies after freezing every
coordinate outside the support. The product inequality then applies
to the two real components of the local observable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

open MeasureTheory NonGaussian

variable {ν : State} {i : Fin 3} {k : ℤ} {F : Pair → ℂ}

private theorem component_nonneg (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local {x | k ≤ 2 * x i} F) {p : ℂ → ℝ} (hp : Continuous p) :
    0 ≤ ∫ z, p (F (mirror i k z)) * p (F z) ∂ν.toMeasure.prod ν.toMeasure := by
  classical
  obtain ⟨A,hA,hAS,hd⟩ := hF.support
  obtain ⟨σ₀⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  let π (σ : SpinConfiguration 2) : SpinConfiguration 2 := fun x => if x ∈ A then σ x else σ₀ x
  have hc : Continuous π := by
    apply continuous_pi
    intro x
    by_cases hx : x ∈ A
    · simpa only [π, ite_eq_left hx] using (continuous_apply x :
        Continuous (fun σ : SpinConfiguration 2 => σ x))
    simp only [π, ite_eq_right hx, continuous_const]
  have hid (σ) : π (π σ) = π σ := by
    funext x
    by_cases hx : x ∈ A <;> simp [π,hx]
  have he (σ) : Set.EqOn (π σ) σ A := fun _ hx => ite_eq_left hx
  refine product_nonneg ν.toMeasure _ π (continuous_flip i k) (flip_involutive i k)
    (flip_preserving hν i k) hc hid ?_ (fun z => p (F z)) (hp.comp hF.continuous)
    (fun σ τ => congrArg p (hd _ _ (he σ) (he τ)))
  intro f hf hπ
  have hl : QFTInfra.LatticeMaximalCorrelation.IsLocalL2 ν.toMeasure A f := by
    refine ⟨hf.measurable, hf.memLp_of_hasCompactSupport (.of_compactSpace _), ?_⟩
    intro σ τ hστ
    have h : π σ = π τ := by
      funext x
      by_cases hx : x ∈ A
      · exact (he σ hx).trans ((hστ x hx).trans (he τ hx).symm)
      simp [π,hx]
    exact (congrFun hπ σ).symm.trans ((congrArg f h).trans (congrFun hπ τ))
  exact ((Threshold.reflected hν).1.axis i k A hA hAS f hl).trans_eq
    (integral_congr_ae (.of_forall fun _ => mul_comm _ _))

theorem form_nonneg (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local {x | k ≤ 2 * x i} F) : 0 ≤ form ν i k F F := by
  have hi {p : ℂ → ℝ} (hp : Continuous p) :
      Integrable (fun z => p (F (mirror i k z)) * p (F z)) (ν.toMeasure.prod ν.toMeasure) :=
    (((hp.comp hF.continuous).comp (continuous_mirror i k)).mul (hp.comp hF.continuous))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [form, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  rw [integral_add (hi Complex.continuous_re) (hi Complex.continuous_im)]
  exact add_nonneg (component_nonneg hν hF Complex.continuous_re)
    (component_nonneg hν hF Complex.continuous_im)

theorem form_nonneg_below (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local {x | 2 * x i ≤ k} F) : 0 ≤ form ν i k F F := by
  rw [← form_mirror ν i k F F]
  exact form_nonneg hν hF.mirror_above

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect
