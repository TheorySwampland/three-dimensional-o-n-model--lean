module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Derivative
import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel

/-! Remove the symmetric crossing weight and obtain exchange for every
continuous observation of a fixed pair of adjacent dyadic patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Q s n l : ℕ} {β : ℝ} {ρ : ProbabilityMeasure (Pair N)}

private def asymmetry (ρ : ProbabilityMeasure (Pair N)) (β : ℝ) (Q : ℕ) :
    C(DoublePatch N Q,ℝ) →L[ℝ] ℝ :=
  let r : C(Pair N,DoublePatch N Q) := ⟨_,continuous_layers N Q 0⟩
  let s : C(DoublePatch N Q,DoublePatch N Q) := ⟨Prod.swap,continuous_swap⟩
  let w : C(Pair N,ℝ) := ⟨_,((continuous_cross N Q β).comp r.continuous).inv₀
    (fun _ => (cross_pos _ _ _).ne')⟩
  (ReflectionKernel.functional ρ.toMeasure w r).comp
    (ContinuousLinearMap.id ℝ _ - ContinuousMap.compCLM ℝ ℝ s)

private theorem asymmetry_apply (ρ : ProbabilityMeasure (Pair N)) (β : ℝ)
    (F : C(DoublePatch N Q,ℝ)) :
    asymmetry ρ β Q F = ∫ p, (cross β (read Q 0 p) (read Q step p))⁻¹ *
      (F (read Q 0 p,read Q step p) - F (read Q step p,read Q 0 p)) ∂ρ.toMeasure := by
  change (∫ p, (cross β (read Q 0 p) (read Q (0+step) p))⁻¹ *
      (F (read Q 0 p,read Q (0+step) p) - F (read Q (0+step) p,read Q 0 p)) ∂ρ.toMeasure) = _
  rw [zero_add]

private theorem asymmetry_zero (hs : SurfaceBound β ρ) (ht : Stationary ρ)
    (hQ : Q = 2^s) (hβ : 0 < β) : asymmetry ρ β Q = 0 := by
  apply ext_of_layerProduct
  intro n l p q
  apply (mul_eq_zero.mp (show coefficient β n * coefficient β l *
      asymmetry ρ β Q (layerProduct p q) = 0 from ?_)).resolve_left
    (mul_pos (coefficient_pos hβ n) (coefficient_pos hβ l)).ne'
  rw [asymmetry_apply,← integral_const_mul]
  refine Eq.trans ?_ (hs.difference_zero ht hQ hβ p q)
  apply integral_congr_ae
  filter_upwards with x
  simp only [difference,term_apply,layerProduct_apply,div_eq_mul_inv]
  ring

theorem SurfaceBound.swap (hs : SurfaceBound β ρ) (ht : Stationary ρ)
    (hQ : Q = 2^s) (hβ : 0 < β) (a : Site) (F : C(DoublePatch N Q,ℝ)) :
    (∫ p, F (layers Q a p) ∂ρ.toMeasure) = ∫ p, F (layers Q a p).swap ∂ρ.toMeasure := by
  let G := F.comp (⟨Prod.swap,continuous_swap⟩ : C(DoublePatch N Q,DoublePatch N Q))
  change _ = ∫ p, G (layers Q a p) ∂ρ.toMeasure
  rw [ht.integral_layers a F,ht.integral_layers a G]
  have hi (f : C(DoublePatch N Q,ℝ)) :
      Integrable (fun p => f (layers Q 0 p)) ρ.toMeasure :=
    (f.continuous.comp (continuous_layers N Q 0)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  let W : C(DoublePatch N Q,ℝ) := ⟨_,continuous_cross N Q β⟩
  apply sub_eq_zero.mp
  rw [← integral_sub (hi F) (hi G)]
  suffices he : (∫ p, (F (layers Q 0 p) - G (layers Q 0 p)) ∂ρ.toMeasure) =
      asymmetry ρ β Q (W*F) by rw [he,asymmetry_zero hs ht hQ hβ]; rfl
  rw [asymmetry_apply]
  apply integral_congr_ae
  filter_upwards with p
  unfold layers
  rw [zero_add]
  change F (read Q 0 p,read Q step p) - F (read Q step p,read Q 0 p) =
    (cross β (read Q 0 p) (read Q step p))⁻¹ *
    (cross β (read Q 0 p) (read Q step p) * F (read Q 0 p,read Q step p) -
     cross β (read Q step p) (read Q 0 p) * F (read Q step p,read Q 0 p))
  rw [cross_swap β (read Q 0 p) (read Q step p),← mul_sub,
    inv_mul_cancel_left₀ (cross_pos β _ _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
