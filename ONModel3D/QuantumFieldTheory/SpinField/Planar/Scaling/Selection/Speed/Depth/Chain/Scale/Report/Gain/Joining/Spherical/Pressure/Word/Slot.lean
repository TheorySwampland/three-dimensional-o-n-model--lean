module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Embed

/-! The zero vector encodes as the zero polynomial. Multilinearity preserves all evaluations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Finset MvPolynomial
open scoped Classical

variable {I τ : Type} {G : I → Type} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℂ (G i)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : (Σ i, G i) ↪ τ)

def slot (i : I) (x : G i) : MvPolynomial τ ℂ :=
  if x = 0 then 0 else X (e ⟨i,x⟩)

omit [∀ i, NormedSpace ℂ (G i)] in
theorem slot_zero (i : I) : slot e i 0 = 0 := by simp [slot]

omit [∀ i, NormedSpace ℂ (G i)] in
theorem extract_slot (f : ∀ s : Finset I, (∀ i : s, G i.val) → E)
    (s : Finset I) (v : ∀ i, G i)
    (h : ∀ w : ∀ i : s, G i.val, ∀ i, w i = 0 → f s w = 0) :
    extract e f (∏ i ∈ s, slot e i (v i)) = f s (fun i => v i.val) := by
  by_cases he : ∃ i ∈ s, v i = 0
  · obtain ⟨i,hi,he⟩ := he
    rw [prod_eq_zero hi (by rw [he,slot_zero]),map_zero]
    exact (h _ ⟨i,hi⟩ he).symm
  refine Eq.trans (congrArg (extract e f) ?_) (extract_prod e f s v)
  refine prod_congr rfl fun i hi => ?_
  exact ite_eq_right (show v i ≠ 0 from fun hv => he ⟨i,hi,hv⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
