module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Elimination
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Selection

/-! Fourth-order elimination uses the prescribed diagonal condition directly.
Neither a Lee–Yang theorem nor a separated-support hypothesis is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Critical Filter MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing}
  {μ : FieldLaw 2}

theorem wickMoment_four (μ : FieldLaw 2) (g : Fin 4 → SpinTest 2) :
    wickMoment μ g = wickSum (fun i j => ∫ ω, ω (g i) * ω (g j) ∂μ.toMeasure) :=
  pairSum_four _

theorem gap_four (h : IntegrableWords μ) (e : SpinSpace 2) (f : Fin 4 → RealTest) :
    h.gap 4 (fun i => directionalTest e (f i)) = -fourthCumulant μ e f := by
  rw [h.gap_apply,wickMoment_four,fourthCumulant,neg_sub]
  rfl

theorem gap_four_diagonal (h : IntegrableWords μ) (hd : DiagonalWick μ)
    (f : RealTest) (hf : ∀ x, 0 ≤ f x) : h.gap 4 (fun _ => componentTest 0 f) = 0 := by
  have hz := gap_four h (EuclideanSpace.single (0 : Fin 2) 1) (fun _ => f)
  rw [hd f hf,neg_zero] at hz
  exact hz

/-- All sixteen fourth-order words with their own pair moments. -/
theorem mixed_four_le (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (l : Fin 4 → Fin 2) {f : Fin 4 → RealTest} (hf : ∀ i x, 0 ≤ f i x) :
    let g := fun i => componentTest (N := 2) (l i) (f i)
    0 ≤ mixedMoment μ g ∧
    mixedMoment μ g ≤ wickSum (fun i j => ∫ ω, ω (g i) * ω (g j) ∂μ.toMeasure) := by
  simpa only [wickMoment_four] using mixedMoment_bound hν hF ha hl l hf

/-- Vanishing of the first component's diagonal cumulant suffices. All
windows are on the original mesh and can overlap, repeat, or vanish. -/
theorem mixed_four_of_diagonal (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hd : DiagonalWick μ) (l : Fin 4 → Fin 2) {f : Fin 4 → RealTest}
    (hf : ∀ i x, 0 ≤ f i x) :
    let g := fun i => componentTest (N := 2) (l i) (f i)
    mixedMoment μ g = wickSum (fun i j => ∫ ω, ω (g i) * ω (g j) ∂μ.toMeasure) := by
  have h := integrableWords_of_limit hl
  exact (h.wick_of_diagonal (limit_wordBound hν hF ha hl) (gap_four_diagonal h hd) l hf).trans
    (wickMoment_four μ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
