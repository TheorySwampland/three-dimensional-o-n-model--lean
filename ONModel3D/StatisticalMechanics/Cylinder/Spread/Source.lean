module

public import ONModel3D.StatisticalMechanics.Cylinder.Spread.Extension
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SpreadBox
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SignalCost
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.FlowLimit
import Mathlib.Tactic

/-! The inverse-distance row estimate bounds the dual energy of the source.
Applying the infinite-lattice inequality with the extension factor as
the site weight restores the unit coefficient of the periodic energy. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread

open Finset PhaseDiagram
open High (Torus)
open Selected (Size)

private theorem lattice :
    ∃ C > (0:ℝ), ∀ {r : ℕ} {U : Finset Site},
    (∀ u ∈ U, (∑ v ∈ U, (1 + dist u v)⁻¹) ≤ Scalar.spreadEnergy * (r:ℝ)^2) →
    ∀ (L : ℕ+) (b : ℝ) (F : Site → ℝ),
    2 * (b * ∑ z ∈ U, cutoff L F z) -
      (∑ z ∈ box (3*L.val), ∑ j : Fin 3,
        (cutoff L F z - cutoff L F (z + Pi.single j 1))^2) ≤
      C * b^2 * (r:ℝ)^2 * U.card := by
  obtain ⟨A,hA,hf⟩ := Scalar.exists_flow_bound
  have hp := Scalar.spreadEnergy_pos
  refine ⟨3 * A^2 * 520 * Scalar.spreadEnergy,by positivity,?_⟩
  intro r U hU L b F
  have hx := Scalar.signal_cost hA U (box (3*L.val)) (fun _ => b) (cutoff L F)
    (fun x => hf _ x _ (support L F))
  have hr : (∑ u ∈ U, ∑ v ∈ U, (1 + dist u v)⁻¹) ≤
      U.card * (Scalar.spreadEnergy * (r:ℝ)^2) :=
    (sum_le_sum hU).trans_eq (by rw [sum_const,nsmul_eq_mul])
  simp only [← mul_sum,← sq,abs_of_nonneg (sq_nonneg b),div_eq_mul_inv] at hx
  refine hx.trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (sq_nonneg b))
    (by positivity : 0 ≤ 3 * A^2 * 520)).trans_eq ?_
  ring

theorem source (P : ℕ) :
    ∃ C > (0:ℝ), ∀ {L a b d : ℕ+}, Size P L a b d → ∀ {r : ℕ} {U : Finset Site},
    U ⊆ box L.val →
    (∀ u ∈ U, (∑ v ∈ U, (1 + dist u v)⁻¹) ≤ Scalar.spreadEnergy * (r:ℝ)^2) →
    ∀ (x : Torus a b d) (F : Torus a b d → ℝ),
      2 * (∑ z ∈ U, centered x F z) - energy F ≤ C * (r:ℝ)^2 * U.card := by
  obtain ⟨C,hC,h⟩ := lattice
  have hK := factor_pos P
  refine ⟨C * factor P,mul_pos hC hK,?_⟩
  intro L a b d hs r U hU hr x F
  have hh := (sub_le_sub le_rfl (extension hs x F)).trans
    (h hr L (factor P) (centered x F))
  rw [sum_congr rfl (fun z hz => cutoff_eq (centered x F) (hU hz))] at hh
  apply le_of_mul_le_mul_left _ hK
  linarith only [hh]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread
