module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Green

/-! Fourier energy of a finite average of spins on the torus. The average
over base points is an exact finite sum; there is no continuum approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Periodic

variable {N : ℕ+} {k : ℕ} {β : ℝ}

variable {T : Type} [AddCommGroup T] [Fintype T]

def blockMean (B : Finset T) (η : PeriodicConfig N T) : SpinSpace N :=
  (B.card : ℝ)⁻¹ • ∑ x ∈ B, (η x).val

omit [AddCommGroup T] [Fintype T] in
theorem continuous_blockMean (N : ℕ+) (B : Finset T) :
    Continuous (blockMean (N := N) B) :=
  (continuous_const (y := (B.card : ℝ)⁻¹)).smul
    (continuous_finsetSum B fun x _ => (show Continuous fun η : PeriodicConfig N T =>
      (η x).val from continuous_subtypeVal.comp (continuous_apply x)))

def blockAverage (B : Finset T) (f : T → ℝ) (x : T) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ b ∈ B, f (x+b)

theorem blockMean_apply (j : Fin N) (B : Finset (DyadicTorus k)) (η : Config N k)
    (x : DyadicTorus k) :
    blockMean B (torusShift x η) j = blockAverage B (component η j) x := by
  let π : SpinSpace N →ₗ[ℝ] ℝ := EuclideanSpace.projₗ j
  change π ((B.card : ℝ)⁻¹ • ∑ b ∈ B, (η (x+b)).val) = _
  rw [map_smul,map_sum,smul_eq_mul]
  rfl

theorem fourier_translate (f : T → ℝ) (b : T) (χ : AddChar T ℂ) :
    finiteTorusFourierCoeff (fun x => f (x+b)) χ =
      finiteTorusFourierCoeff f χ * (starRingEnd ℂ) (χ b) := by
  rw [finiteTorusFourierCoeff,finiteTorusFourierCoeff,← χ.map_neg_eq_conj,Finset.sum_mul]
  rw [← Equiv.sum_comp (Equiv.addRight b) (fun x => (f x : ℂ) * χ x * χ (-b))]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_assoc,← χ.map_add_eq_mul]
  simp

theorem fourier_blockAverage (B : Finset T) (f : T → ℝ) (χ : AddChar T ℂ) :
    finiteTorusFourierCoeff (blockAverage B f) χ =
      (B.card : ℂ)⁻¹ * (finiteTorusFourierCoeff f χ * (starRingEnd ℂ) (∑ b ∈ B, χ b)) := by
  calc
    _ = (B.card : ℂ)⁻¹ * ∑ b ∈ B, finiteTorusFourierCoeff (fun x => f (x+b)) χ := by
      simp only [finiteTorusFourierCoeff,blockAverage,Complex.ofReal_mul,Complex.ofReal_inv,
        Complex.ofReal_natCast,Complex.ofReal_sum,mul_assoc,← Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by simp only [fourier_translate,map_sum,Finset.mul_sum]

theorem block_modeSquare (B : Finset T) (f : T → ℝ) (χ : AddChar T ℂ) :
    Complex.normSq (finiteTorusFourierCoeff (blockAverage B f) χ) =
      Complex.normSq (finiteTorusFourierCoeff f χ) * finiteTorusBlockCharacterWeight B χ := by
  rw [fourier_blockAverage,finiteTorusBlockCharacterWeight,map_mul,map_inv₀,map_mul,
    Complex.normSq_conj,← Complex.ofReal_natCast,Complex.normSq_ofReal,sq]
  simp only [div_eq_mul_inv]
  ring

theorem block_parseval (B : Finset (DyadicTorus k)) (η : Config N k) :
    (∑ j, ∑ χ : Frequency k, modeSquare j χ η * finiteTorusBlockCharacterWeight B χ) =
      (Fintype.card (DyadicTorus k) : ℝ) *
        ∑ x, ‖blockMean B (torusShift x η)‖^2 := by
  have he (j : Fin N) :
      (∑ χ : Frequency k, modeSquare j χ η * finiteTorusBlockCharacterWeight B χ) =
        (Fintype.card (DyadicTorus k) : ℝ) *
          ∑ x, blockMean B (torusShift x η) j ^ 2 := by
    simp only [modeSquare,← block_modeSquare,parseval,blockMean_apply]
  simp only [he,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_coordinate_sq]

end Periodic

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
