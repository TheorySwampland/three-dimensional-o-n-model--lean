module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Slope

/-! # Integrating several groups of private heights

In a nonempty group, fix the pivot and the differences, then average
over a new common minimum. The next group is treated with those choices
fixed. Disjoint groups preserve one another's coordinate values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory
open scoped ENNReal

open QFTInfra.Foundation

/-- All the choices of pivots and differences are universal. For each
such choice the final test is an iterated integral over full intervals. -/
def DoseBound (B : ℝ≥0∞) : List (Finset Site) → (Coefficient → ℝ≥0∞) → Prop
  | [], F => ∀ b, F (raw b) ≤ B
  | S :: L, F => ∀ i : ↥S, ∀ d ∈ cube {j : ↥S // j ≠ i},
      DoseBound B L (integrate i d F)

theorem chain {L : List (Finset Site)} (hL : ∀ S ∈ L, S.Nonempty)
    {F : Coefficient → ℝ≥0∞} (hf : Measurable F) {B : ℝ≥0∞}
    (hb : DoseBound B L F) :
    (∫⁻ b, F (raw b) ∂uniform) ≤ (L.map cost).prod * B := by
  induction L generalizing F with
  | nil =>
    refine (lintegral_mono (μ := uniform) (g := fun _ => B) (fun b => hb b)).trans_eq ?_
    simp
  | cons S L ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc]
    apply average S (hL S List.mem_cons_self) hf
    intro i d hd
    exact ih (fun T hT => hL T (List.mem_cons_of_mem S hT))
      (measurable_integrate i d hf) (hb i d hd)

theorem estimate {I : Type} (X : I → Point 2)
    {L : List (Finset Site)} (hL : ∀ S ∈ L, S.Nonempty)
    {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) {B : ℝ≥0∞}
    (hb : DoseBound B L (fun a => F (fun i => observe a (X i)))) :
    (∫⁻ b, F (fun i => value b (X i)) ∂uniform) ≤ (L.map cost).prod * B := by
  simpa only [observe_raw] using chain hL (F := fun a => F (fun i => observe a (X i)))
    (hf.comp (Measurable.of_eval fun i => measurable_observe (X i))) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
