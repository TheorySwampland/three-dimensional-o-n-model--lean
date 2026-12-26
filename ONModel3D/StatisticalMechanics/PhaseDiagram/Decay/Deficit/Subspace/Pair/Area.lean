module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Pair.Row

/-! Summing the projected rows with the physical number of cells on each layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Filter

variable {η C A b ε : ℝ} {R r k : ℕ} {L : Site → Site → ℝ}
    {p : ℤ} {M : Mesh A R r p ε}

def pairCost (b C : ℝ) : ℝ := 75 * 502 * 8 * b^2 * C^2

namespace Mesh

variable (M : Mesh A R r p ε)

theorem gain_edge (hη : η ≤ 1/20) (i : M.Part) :
    gain R η (M.edge i)^2 ≤ ((R:ℝ)/M.height i)^(-2+4*η) := by
  have ht : (0:ℝ) < M.height i := Nat.cast_pos.mpr (M.height_pos i)
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr M.scales.radius
  have hh : gain R η (M.edge i) ≤ gain R η (M.height i) :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (M.edges i).2) hr.le) (by linarith)
  refine (pow_le_pow_left₀ gain_nonneg hh 2).trans_eq ?_
  rw [gain, ← Real.rpow_mul_natCast (by positivity), ← inv_div,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  push_cast
  congr 1
  ring

theorem expense_layer (hη : 0 < η) (hη' : η ≤ 1/20) (i : M.Part) :
    (#(M.sites i):ℝ) * (502 * b^2 * expense R η C (M.edge i)) ≤
      pairCost b C * (r:ℝ)^((A+2)*(3*ε + 4*η)) := by
  have hp := M.positive
  have ht : (0:ℝ) < M.height i := Nat.cast_pos.mpr (M.height_pos i)
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr M.scales.radius
  refine (mul_le_mul_of_nonneg_right (M.sites_count i)
    (mul_nonneg (by positivity) expense_nonneg)).trans ?_
  calc
    _ = (75 * 502 * b^2 * C^2) *
        (((M.height i:ℝ) * (R:ℝ)^2 / (M.edge i:ℝ)^3) * gain R η (M.edge i)^2) := by
          unfold expense; ring
    _ ≤ (75 * 502 * b^2 * C^2) * ((8 * ((R:ℝ)/M.height i)^(2+3*ε)) *
        ((R:ℝ)/M.height i)^(-2+4*η)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (M.dimensions i) (M.gain_edge hη' i)
            (sq_nonneg _) (by positivity)) (by positivity)
    _ = pairCost b C * ((R:ℝ)/M.height i)^(3*ε + 4*η) := by
          rw [mul_assoc 8, ← Real.rpow_add (by positivity),
            show 2+3*ε+(-2+4*η) = 3*ε+4*η by ring]
          unfold pairCost
          ring
    _ ≤ _ := by
          rw [Real.rpow_mul (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (M.ratio_le i)
            (by positivity)) (by unfold pairCost; positivity)

end Mesh

theorem Basis.pair_square (P : Basis M k b) (h : Pairing M.whole R η C L) (hη : η ≤ 1/20) :
    ∑ x ∈ M.whole, ∑ y ∈ M.whole, (∑ z ∈ M.whole, P.lowKernel x z * L z y)^2 ≤
      ((M.B:ℝ)+1) * (pairCost b C * (r:ℝ)^((A+2)*(3*ε+4*η))) := by
  have h₁ (x) (hx : x ∈ M.whole) : ∃ i, x ∈ M.sites i := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact ⟨i, hi⟩
  refine (Source.cover_sum h₁ (f := fun x => ∑ y ∈ M.whole,
    (∑ z ∈ M.whole, P.lowKernel x z * L z y)^2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  have h₂ (i : M.Part) :
      ∑ x ∈ M.sites i, ∑ y ∈ M.whole, (∑ z ∈ M.whole, P.lowKernel x z * L z y)^2 ≤
      pairCost b C * (r:ℝ)^((A+2)*(3*ε+4*η)) := by
    refine (sum_le_sum fun x hx => P.row h hx).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact M.expense_layer h.exponent hη i
  refine (sum_le_sum fun i _ => h₂ i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_option, Fintype.card_fin]
  push_cast
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
