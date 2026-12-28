module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Product

/-! The discrete labels of a whole panel can be regrouped into a
word of single-tile labels. Relabelling leaves the private density
and every reconstruction error unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter

open MeasureTheory

def Channel.Decoder.relabel {W V X : Type} [Fintype W] [Fintype V] [MeasurableSpace W]
    [MeasurableSingletonClass W] [MeasurableSpace V] [MeasurableSpace X]
    {ρ : Measure X} (D : Channel.Decoder W X ρ) (e : W ≃ V) : Channel.Decoder V X ρ where
  word := e ∘ D.word
  measurable := (measurable_of_finite e).comp D.measurable
  weight := D.weight
  integrable := D.integrable
  positive := D.positive
  unit := by
    intro v
    have he : (e ∘ D.word) ⁻¹' {v} = D.word ⁻¹' {e.symm v} := by
      ext x
      exact e.eq_symm_apply.symm
    rw [he,D.unit]

namespace Quantize.Plan

open Channel (Decoder)
open UniqueCFT.Report (Law)
variable {E H B C : Type} [MeasurableSpace E] [MeasurableSpace H]
    {π : Measure E} [IsProbabilityMeasure π] (P : Plan H π)
    [Fintype B] (e : B ≃ C) (I : Type)

def bundle : (P.power B).Alphabet ((B × I) × Fin 2) ≃ (C → P.Alphabet (I × Fin 2)) where
  toFun w j := (w.1 (e.symm j),block (m := P.m) w.2 (e.symm j))
  invFun k := (fun b => (k (e b)).1,fun u => (k (e u.1.1)).2 (u.1.2,u.2))
  left_inv := by
    rintro ⟨h,w⟩
    apply Prod.ext
    · funext i
      exact congrArg h (e.symm_apply_apply i)
    funext u
    simp only [block,e.symm_apply_apply]
  right_inv := by
    intro k
    funext j
    apply Prod.ext
    · exact congrArg (fun i => (k i).1) (e.apply_symm_apply j)
    funext u
    simp only [block,e.apply_symm_apply]

variable {I} [Fintype I] [Fintype C] [Fintype H] [DecidableEq I] [DecidableEq B]
    [DecidableEq C] [MeasurableSingletonClass H]

def decoder (I : Type) [Fintype I] [DecidableEq I] :
    Decoder (C → P.Alphabet (I × Fin 2)) ((B → E) × ((B × I) × Fin 2 → ℝ))
      ((Measure.pi fun _ : B => π).prod volume) :=
  (((P.power B).partition ((B × I) × Fin 2)).decoder).relabel (P.bundle e I)

omit [DecidableEq B] in
theorem bundle_mass {F : C → E → I × Fin 2 → ℝ} (hF : ∀ j, Measurable (F j))
    (w : (P.power B).Alphabet ((B × I) × Fin 2)) :
    (Law.array fun j => (P.partition (I × Fin 2)).law (hF j)).mass (P.bundle e I w) =
      ((P.power B).partition ((B × I) × Fin 2)).mass (rows (F ∘ e)) w := by
  obtain ⟨h,w⟩ := w
  refine Eq.trans ?_ (P.mass_rows (F := F ∘ e) (fun b => hF (e b)) h w).symm
  let g (j : C) := (P.partition (I × Fin 2)).mass (F j)
    (h (e.symm j),block (m := P.m) w (e.symm j))
  refine (e.prod_comp g).symm.trans ?_
  exact Finset.prod_congr rfl fun b _ => by simp only [g,e.symm_apply_apply,Function.comp_apply]

theorem loss_eq {F : C → E → I × Fin 2 → ℝ} (hF : ∀ j, Measurable (F j)) :
    let D := P.decoder e I
    (∫ p, |D.weight p * (Law.array fun j =>
        (P.partition (I × Fin 2)).law (hF j)).mass (D.word p) - weight (rows (F ∘ e)) p|
      ∂(Measure.pi fun _ : B => π).prod volume) =
        ((P.power B).partition ((B × I) × Fin 2)).loss (rows (F ∘ e)) := by
  intro D
  exact integral_congr_ae (.of_forall fun p =>
    congrArg (fun t => |D.weight p * t - weight (rows (F ∘ e)) p|)
      (P.bundle_mass e hF (((P.power B).partition ((B × I) × Fin 2)).word p)))

end Quantize.Plan
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
end
