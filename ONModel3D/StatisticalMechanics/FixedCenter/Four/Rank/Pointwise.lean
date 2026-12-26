module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Bin

/-! Deterministic form of center/pair.md (4). Only the explicit
error sums need to be integrated. There is no measurable choice of a
spectral basis or of site classes in the hypotheses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] [DecidableEq T] {K D : Matrix T T ℝ} {L e : ℝ}

theorem pointwise (hK : K.PosSemidef) (hd : ∀ i, K i i ≤ 1) (S : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {m : ℕ} {v : ℕ → ℝ} (hv : ∀ j ≤ m, 0 ≤ v j) (hlast : 1 ≤ 4 * v m)
    (hdbl : ∀ j < m, v (j + 1) ≤ 2 * v j)
    {B : ℕ → Matrix T T ℝ} {F f : ℕ → ℝ} (hs : ∀ j < m, Scale K (B j) (F j) (f j))
    (hm : ∀ j < m, F j ≤ M) :
    ∃ bin : T → ℕ, (∀ i, bin i ≤ m) ∧
      (∑ i, if bin i = 0 then 0 else v (bin i)^2) ≤
        (∑ j ∈ range m, 4 * v j * (lowTail K (B j) (v j) + 2 * f j)) ∧
      (∀ j ≤ m, ∀ c : T → ℝ, 0 ≤ c → (∀ i, bin i ≠ j → c i = 0) →
        c ⬝ᵥ K *ᵥ c ≤ 8 * v j * (∑ i, c i)^2 + 4 * M * ∑ i, c i^2) ∧
      (∑ i, ∑ j, max (K i j - 4 * √(v (bin i) * v (bin j))) 0 ^ 2) ≤
        18 * (m + 1 : ℝ)^2 * loss hK S M := by
  let P (j : ℕ) := if hj : j < m then (hs j hj).split hK (hm j hj) else Split.last hK hM
  have hp (i : T) : (P m).column i ≤ 4 * v m := by
    simpa only [P, dite_false, lt_self_iff_false, Split.last_column] using (hd i).trans hlast
  obtain ⟨bin, hb, hc, hq, he⟩ := Split.choose P hM S hv hdbl hp
  refine ⟨bin, hb, hc.trans (sum_le_sum fun j hj => ?_), hq, he⟩
  have hj' := mem_range.mp hj
  simp only [P, dite_eq_left hj']
  exact (mul_le_mul_of_nonneg_left ((hs j hj').tail_le hK (hm j hj') (v j))
    (mul_nonneg zero_le_two (hv j hj'.le))).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
