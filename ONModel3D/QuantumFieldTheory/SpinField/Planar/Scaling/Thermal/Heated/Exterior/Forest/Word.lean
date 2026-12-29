module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Restrict

/-! A fixed magnetic word shares the thermal correction at precisely
the hot labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Thermal.Dose.Forest Thermal.Dose.Cumulant Thermal.Dose.Prediction
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open MeasureTheory NonGaussian Finset

variable {n p : ℕ}

def tone (n : ℕ) (c : Fin p → Fin 2) : Fin n ⊕ Fin p → Fin 2 :=
  Sum.elim (fun _ => 0) c

def isHot (i : Fin n ⊕ Fin p) : Prop := i.isLeft = true

instance : DecidablePred (isHot (n := n) (p := p)) :=
  fun i => inferInstanceAs (Decidable (i.isLeft = true))

theorem colour_word (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (x : Fin n → LatticeBond) (y : Fin p → LatticeBond) (c : Fin p → Fin 2)
    (σ : SpinConfiguration 2) :
    colour ν T M R K (Sum.elim x y) isHot (tone n c) univ σ =
      corrected ν T M R K x univ σ * ∏ i, leg ν R true (c i) (y i) σ := by
  have hh : (univ : Finset (Fin n ⊕ Fin p)).filter isHot = univ.map Function.Embedding.inl := by
    ext i
    cases i <;> simp [isHot]
  rw [colour,hh,corrected_map,Fintype.prod_sum_type]
  simp [tone,isHot,Function.comp_def]

theorem Spaced.split {R : ℕ} {d : ℝ} {y : Fin p → LatticeBond}
    (h : Spaced R d y) (x : Fin n → LatticeBond) :
    ∀ i l, ¬isHot i → ¬isHot l → i ≠ l → d * R ≤ gap (Sum.elim x y i) (Sum.elim x y l) := by
  rintro (i|i) (l|l) hi hl hil
  · exact (hi rfl).elim
  · exact (hi rfl).elim
  · exact (hl rfl).elim
  exact (h.2 i l (fun e => hil (congrArg Sum.inr e))).trans (le_add_of_nonneg_left zero_le_one)

theorem integrable_colour (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : Fin n → LatticeBond) (y : Fin p → LatticeBond) (c : Fin p → Fin 2) :
    Integrable (fun σ => colour ν T M R K (Sum.elim x y) isHot (tone n c) univ σ) ν.toMeasure := by
  simp_rw [colour_word]
  exact ((continuous_corrected ν T M R K x univ).mul
    (continuous_finsetProd _ fun i _ => continuous_leg ν R true (c i) (y i))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
end
