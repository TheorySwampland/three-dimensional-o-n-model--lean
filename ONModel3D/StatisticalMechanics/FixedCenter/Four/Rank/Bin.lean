module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Family

/-! Assign each site to its first admissible scale. The charge
for every noninitial assignment is paid at the preceding scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] [DecidableEq T] {K D : Matrix T T ℝ} {L e : ℝ}

variable {hK : K.PosSemidef} {M : ℝ} {m : ℕ} {v : ℕ → ℝ}

private theorem first_choice (P : ℕ → Split hK M)
    (hv : ∀ j ≤ m, 0 ≤ v j) (hdbl : ∀ j < m, v (j + 1) ≤ 2 * v j)
    (hlast : ∀ i, (P m).column i ≤ 4 * v m) :
    ∃ bin : T → ℕ, (∀ i, bin i ≤ m) ∧ (∀ i, (P (bin i)).column i ≤ 4 * v (bin i)) ∧
      (∑ i, if bin i = 0 then 0 else v (bin i)^2) ≤
        ∑ j ∈ range m, 2 * v j * ∑ i, max ((P j).column i - 2 * v j) 0 := by
  classical
  have ha (i : T) : ∃ j, j ≤ m ∧ (P j).column i ≤ 4 * v j := ⟨m, le_rfl, hlast i⟩
  let bin (i : T) := Nat.find (ha i)
  have hb (i : T) : bin i ≤ m ∧ (P (bin i)).column i ≤ 4 * v (bin i) := Nat.find_spec (ha i)
  refine ⟨bin, fun i => (hb i).1, fun i => (hb i).2, ?_⟩
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_le_sum fun i _ => ?_
  let f (j : ℕ) := 2 * v j * max ((P j).column i - 2 * v j) 0
  have hf : ∀ j ∈ range m, 0 ≤ f j := fun j hj =>
    mul_nonneg (mul_nonneg zero_le_two (hv j (mem_range.mp hj).le)) (le_max_right _ _)
  have hbi := (hb i).1
  match he : bin i with
  | 0 =>
    rw [ite_eq_left rfl]
    exact sum_nonneg hf
  | j + 1 =>
    have hj : j < m := by omega
    have hbad : 4 * v j < (P j).column i := by
      by_contra! h
      have hh : bin i ≤ j := Nat.find_min' (ha i) ⟨hj.le, h⟩
      omega
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    have hh : 2 * v j ≤ max ((P j).column i - 2 * v j) 0 :=
      le_trans (by linarith only [hbad]) (le_max_left _ _)
    refine le_trans ?_ (single_le_sum hf (mem_range.mpr hj))
    rw [sq]
    exact mul_le_mul (hdbl j hj) ((hdbl j hj).trans hh) (hv _ hj)
      (mul_nonneg zero_le_two (hv j hj.le))

theorem Split.choose (P : ℕ → Split hK M) (hM : 0 ≤ M) (S : ℝ)
    (hv : ∀ j ≤ m, 0 ≤ v j) (hdbl : ∀ j < m, v (j + 1) ≤ 2 * v j)
    (hlast : ∀ i, (P m).column i ≤ 4 * v m) :
    ∃ bin : T → ℕ, (∀ i, bin i ≤ m) ∧
      (∑ i, if bin i = 0 then 0 else v (bin i)^2) ≤
        (∑ j ∈ range m, 2 * v j * ∑ i, max ((P j).column i - 2 * v j) 0) ∧
      (∀ j ≤ m, ∀ c : T → ℝ, 0 ≤ c → (∀ i, bin i ≠ j → c i = 0) →
        c ⬝ᵥ K *ᵥ c ≤ 8 * v j * (∑ i, c i)^2 + 4 * M * ∑ i, c i^2) ∧
      (∑ i, ∑ j, max (K i j - 4 * √(v (bin i) * v (bin j))) 0 ^ 2) ≤
        18 * (m + 1 : ℝ)^2 * loss hK S M := by
  obtain ⟨bin, hb, hc, h⟩ := first_choice P hv hdbl hlast
  refine ⟨bin, hb, h, ?_, Split.family_mass hM S P v bin hb hc⟩
  intro j hj c hc' hs
  refine (P j).quadratic (hv j hj) hc' fun i hi => ?_
  have he : bin i = j := by_contra fun h => hi (hs i h)
  simpa only [he] using hc i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
