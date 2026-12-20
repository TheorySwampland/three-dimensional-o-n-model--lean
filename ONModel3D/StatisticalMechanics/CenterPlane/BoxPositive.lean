module

public import ONModel3D.StatisticalMechanics.CenterPlane.BoxMirror

/-! Reflection invariance and positivity of the centered free cube,
center-plane/normal.md, lines 3–9 and 95–108, and diamond.md, lines 3–10.
The positive side includes every site on the reflecting plane. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory PhaseDiagram

variable {N : ℕ+}

theorem box_positive (β : ℝ) (k : Fin 3) (r : ℕ) {F : Pattern N (box r) → ℝ}
    (hc : Continuous F) (hd : ∀ η ζ : Pattern N (box r),
      (∀ x : ↥(box r), 0 ≤ x.val k → η x = ζ x) → F η = F ζ) :
    0 ≤ ∫ η, F η * F (η ∘ (boxMirror k r).flip) ∂(patternLaw β (box r) 0).toMeasure := by
  rw [integral_patternLaw, finiteExpectation]
  refine div_nonneg ?_ (partition_pos β (box r) 0).le
  have hf : Continuous (fun η : Pattern N (box r) => η ∘ (boxMirror k r).flip) :=
    continuous_pi fun x => continuous_apply ((boxMirror k r).flip x)
  refine (boxMirror k r).integral_nonneg_of_square
    ((hc.mul (hc.comp hf)).mul (continuous_weight β (box r) 0)) ?_
  intro σ
  obtain ⟨G, hG⟩ := weight_stitch k r β σ
  have he (η ζ : ↥(boxMirror k r).side → Spin N) :
      F ((boxMirror k r).stitch σ η ζ) = F ((boxMirror k r).stitch σ η η) :=
    hd _ _ fun x hx => (boxMirror k r).stitch_left σ η ζ η ((boxMirror_closed k r x).mpr hx)
  refine ⟨fun η => F ((boxMirror k r).stitch σ η η) * G η, fun η ζ => ?_⟩
  rw [(boxMirror k r).stitch_flip, he η ζ, he ζ η, hG, mul_mul_mul_comm]

theorem box_integral_flip (β : ℝ) (k : Fin 3) (r : ℕ) {F : Pattern N (box r) → ℝ}
    (_hc : Continuous F) :
    (∫ η, F (η ∘ (boxMirror k r).flip) ∂(patternLaw β (box r) 0).toMeasure) =
      ∫ η, F η ∂(patternLaw β (box r) 0).toMeasure := by
  rw [integral_patternLaw, integral_patternLaw, finiteExpectation, finiteExpectation]
  apply congrArg (· / _)
  have he : (∫ η, F (η ∘ (boxMirror k r).flip) *
      weight β (box r) 0 (η ∘ (boxMirror k r).flip) ∂reference N (box r)) =
      ∫ η, F η * weight β (box r) 0 η ∂reference N (box r) :=
    integral_spinProduct_reindex (boxMirror k r).twice.toPerm
      (fun η => F η * weight β (box r) 0 η)
  simpa only [weight_reflect] using he

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
