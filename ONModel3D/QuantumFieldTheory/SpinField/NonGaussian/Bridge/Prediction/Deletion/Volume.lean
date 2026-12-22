module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Word

/-! Zero radii outside a region give its exact free law, independent of the ambient graph. The same identity applies to any charge supported in the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY XY.Current
open scoped ENNReal InnerProductSpace
variable {β : ℝ} (hβ : 0 ≤ β) {Λ U : Finset Site}

def restrictRadii (Λ U : Finset Site) (i : ↥Λ) : ℝ := if i.val ∈ U then 1 else 0

theorem restrict_nonneg (Λ U : Finset Site) : 0 ≤ restrictRadii Λ U :=
  fun _ => ite_nonneg zero_le_one le_rfl

theorem restrict_le (Λ U : Finset Site) : restrictRadii Λ U ≤ 1 := by
  intro i
  simp only [restrictRadii,Pi.one_apply]
  split <;> simp

theorem restricted_weight (h : U ⊆ Λ) (x : ↥Λ → Circle) :
    angleWeight (freeGraph hβ Λ).charge ((freeGraph hβ Λ).weaken (restrictRadii Λ U)) 1 x =
      angleWeight (bondCharge Λ) (freeCoupling β U Λ) 1 x := by
  rw [← angleWeight_internal .blue β h,interaction_internal,angleWeight,angleWeight]
  apply congrArg Real.exp
  let f : ↥(internalBonds U) ↪ ↥(internalBonds Λ) :=
    ⟨fun e => ⟨e.val,internal_mono h e.property⟩,fun _ _ he => Subtype.ext (congrArg (fun v : ↥(internalBonds Λ) => v.val) he)⟩
  refine (Fintype.sum_of_injective f f.injective _ _ ?_ ?_).symm
  · intro e he
    have hn : ¬(e.val.1 ∈ U ∧ target e.val ∈ U) :=
      fun he' => he ⟨⟨e.val,mem_internal.mpr he'⟩,rfl⟩
    by_cases hx : e.val.1 ∈ U
    · have hy := (not_and.mp hn) hx
      simp [Graph.weaken,freeGraph,restrictRadii,hy]
    simp [Graph.weaken,freeGraph,restrictRadii,hx]
  · intro e
    obtain ⟨hx,hy⟩ := mem_internal.mp e.property
    have hw : (freeGraph hβ Λ).weaken (restrictRadii Λ U) (f e) = β := by
      simp [Graph.weaken,restrictRadii,freeGraph,show (f e).val = e.val from rfl,hx,hy]
    rw [hw,freeGraph_charge]
    rfl

theorem restricted_fourier (h : U ⊆ Λ) (p : XY.Charge ↥U) :
    fourier (freeGraph hβ Λ).charge ((freeGraph hβ Λ).weaken (restrictRadii Λ U)) (extendCharge h p) =
      (moment (freeLaw β U) p).re := by
  rw [← readings_charge_one,readings_free β (Finset.Subset.refl U) h,fourier_eq]
  simp only [angleAverage,partition,restricted_weight hβ h]

theorem restricted_response (h : U ⊆ Λ) (a b : ↥Λ) (ha : a.val ∈ U) (hb : b.val ∈ U) :
    response (freeGraph hβ Λ) (restrictRadii Λ U) a b =
      response (freeGraph hβ U) 1 ⟨a.val,ha⟩ ⟨b.val,hb⟩ := by
  let p : XY.Charge ↥U := evaluation ⟨a.val,ha⟩ / evaluation ⟨b.val,hb⟩
  have he : evaluation a / evaluation b = extendCharge h p := by
    apply DFunLike.ext
    intro x
    rfl
  have h₁ : restrictRadii Λ U a = 1 := ite_eq_left ha
  have h₂ : restrictRadii Λ U b = 1 := ite_eq_left hb
  rw [response,h₁,h₂,Real.sqrt_one,mul_one,one_mul,he,restricted_fourier hβ h,
    response_one,freeGraph_fourier]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
