module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Factor

/-! Occupied coordinates need not use the order of the ambient
grid. A matching sparse reading is enough to read their product.
The empty slots contain the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array

open Finset
open scoped Classical

variable {I J K A E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ContinuousMultilinearMap ℝ (fun _ : I => E) ℝ} {U : I → A → E}
    {f : J → I} {g : K → I} {e : E} {L : (J → E) → ℝ}

def Insert (P : ContinuousMultilinearMap ℝ (fun _ : I => E) ℝ)
    (e : E) (f : J → I) (L : (J → E) → ℝ) :=
  ∀ X : I → E, (∀ i, i ∉ Set.range f → X i = e) → P X = L (X ∘ f)

theorem Insert.read (h : Insert P e f L) (hf : Function.Injective f)
    (hu : ∀ i, i ∉ Set.range f → ∑ x, U i x = e) (a : J → A → ℝ) :
    ∑ w, row P U w * ∏ j, a j (w (f j)) = L (fun j => mix (U (f j)) (a j)) := by
  rw [place,h _ (fun i hi => (localize_off U f a hi).trans (hu i hi))]
  exact congrArg L (funext fun j => by rw [Function.comp_apply,localize_at f a hf])

omit [Fintype I] [Fintype J] [Fintype K] in
theorem inject {f : J → I} {g : K → I} (hf : Function.Injective f)
    (hg : Function.Injective g) (hd : ∀ j k, f j ≠ g k) :
    Function.Injective (Sum.elim f g) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hf h)
  · exact (hd i j h).elim
  · exact (hd j i h.symm).elim
  exact congrArg Sum.inr (hg h)

theorem pair {L : (J ⊕ K → E) → ℝ} (h : Insert P e (Sum.elim f g) L)
    (hf : Function.Injective f) (hg : Function.Injective g) (hd : ∀ j k, f j ≠ g k)
    (hu : ∀ i, ∑ x, U i x = e) (a : J → A → ℝ) (b : K → A → ℝ) :
    ∑ w, row P U w * ((∏ j, a j (w (f j))) * ∏ k, b k (w (g k))) =
      L (Sum.elim (fun j => mix (U (f j)) (a j)) (fun k => mix (U (g k)) (b k))) := by
  have he := h.read (U := U) (inject hf hg hd) (fun i _ => hu i) (Sum.elim a b)
  simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr] at he
  exact he.trans (congrArg L (funext fun i => by cases i <;> rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array
end
