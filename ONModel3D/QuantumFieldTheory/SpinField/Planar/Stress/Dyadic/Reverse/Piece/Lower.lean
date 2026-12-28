module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Testing the marginal comparison by the positive part of the alleged
defect gives a lower bound on the conditional density, almost everywhere
for the original free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open WallGate.Door

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D J K : Finset LatticeBond}
  {A B S I : Finset Site} {F G : Observable} {M δ : ℝ} {v : Observable}

theorem Ratio.lower (h : Ratio ν D K I S v) (hi : Disjoint I S)
    (hc : Controls ν D K S (1 + δ)) (hδ : 0 ≤ δ) :
    ∀ᵐ σ ∂ν.toMeasure, 1 - δ ≤ v σ := by
  let w : Observable := fun σ => max (1 - (1 + δ) * v σ) 0
  have hw : Continuous w :=
    (continuous_const.sub (continuous_const.mul h.cont)).max continuous_const
  have hs : DependsOn w (S : Set Site) := by
    intro σ τ he
    unfold w
    rw [h.support he]
  have hp := hc w hw (fun _ => le_max_right _ _) hs
  rw [h.identity w hw (Exterior.of_support hi hs)] at hp
  have he (σ) : w σ ^ 2 = w σ - (1 + δ) * (w σ * v σ) := by
    unfold w
    rcases le_total (1 - (1 + δ) * v σ) 0 with h₁ | h₁
    · rw [max_eq_right h₁]
      ring
    · rw [max_eq_left h₁]
      ring
  have hz : cut ν D (fun σ => w σ ^ 2) = 0 := by
    apply le_antisymm _ (cut_nonneg ν D fun _ => sq_nonneg _)
    simp only [he]
    rw [cut_sub ν D hw ((hw.fun_mul h.cont).const_mul (1 + δ))]
    apply sub_nonpos.mpr
    refine hp.trans_eq ?_
    simp only [cut, mul_assoc, integral_const_mul]
  have ha := (integral_eq_zero_iff_of_nonneg
    (fun σ => mul_nonneg (sq_nonneg _) (factor_pos ν D σ).le)
    (cut_integrable ν D (F := fun σ => w σ ^ 2) (hw.pow 2))).mp hz
  filter_upwards [ha] with σ hσ
  have h₁ : w σ ^ 2 = 0 := (mul_eq_zero.mp hσ).resolve_right (factor_pos ν D σ).ne'
  have h₂ : 1 - (1 + δ) * v σ ≤ 0 := (le_max_left _ _).trans_eq (sq_eq_zero_iff.mp h₁)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + δ)
  nlinarith only [h₂,sq_nonneg δ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece
end
