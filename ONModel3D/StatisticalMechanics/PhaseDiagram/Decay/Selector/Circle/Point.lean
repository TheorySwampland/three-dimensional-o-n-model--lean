module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Direct

/-! The masses of the permutations at points in general position, nullcone/diagram.md (1) with
a constant which depends on the number of marks: the density is at most a constant times the
product of the inverse distances along the permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter Function Set
open scoped Topology
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_nonneg)

variable {N : ℕ+} {i j m : Fin N} {β : ℝ} {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration N)}
  {n a : ℕ} {b c C : ℝ} {W : Fin n → Fin n → ℝ}

theorem seatSum_upper (hW : ∀ k l, W k l = W l k) (h0 : ∀ k l, 0 ≤ W k l) (hC : 1 ≤ C)
    (hCW : ∀ k l, W k l ≤ C) (s D : Finset (Fin n)) :
    seatSum W s D ≤ (C * ((n + n : ℕ) + 1)) ^ (n + n) := by
  have h1 : (seats s D).card ≤ n + n := by
    rw [card_seats]
    exact add_le_add ((Finset.card_le_univ s).trans_eq (Fintype.card_fin n))
      ((Finset.card_le_univ D).trans_eq (Fintype.card_fin n))
  exact pairSum_upper (fun _ _ => hW _ _) (fun _ _ => h0 _ _) hC (fun _ _ => hCW _ _) _ _ h1

/-- The explicit bounds are bounded for weights in a compact interval. -/
theorem psi_le (hW : ∀ k l, W k l = W l k) (h0 : ∀ k l, 0 ≤ W k l) (hc : 0 < c)
    (hcW : ∀ k l, k ≠ l → c ≤ W k l) (hC : 1 ≤ C) (hCW : ∀ k l, W k l ≤ C) (hb : 0 ≤ b) (ha : 1 ≤ a)
    (hn : n = 2 * a) (o : Fin n) :
    0 < pairSum W Finset.univ ∧
    psi b a W ≤ (C * ((n + n : ℕ) + 1)) ^ (n + n) * ((b ^ 2 / 2 + b / 2) * (2 ^ n + n) *
      (C * ((n + n : ℕ) + 1)) ^ (n + n) / (a * c ^ a)) ^ a ∧
    psiOdd b a W o ≤ (C * ((n + n : ℕ) + 1)) ^ (n + n) * ((b ^ 2 / 2 + b / 2) * (2 ^ n + n) *
      (C * ((n + n : ℕ) + 1)) ^ (n + n) / (a * c ^ a)) ^ a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  set K := (C * ((n + n : ℕ) + 1)) ^ (n + n) with hK
  have hK0 : 0 ≤ K := pow_nonneg (mul_nonneg (by linarith) (by positivity)) _
  have h1 : c ^ a ≤ pairSum W Finset.univ := pairSum_lower hW h0 hc.le hcW a _
    (by rw [Finset.card_univ, Fintype.card_fin, hn])
  have h2 : 0 < pairSum W Finset.univ := (pow_pos hc a).trans_le h1
  have hs (s D : Finset (Fin n)) := seatSum_upper hW h0 hC hCW s D
  have h3 : pairSum W Finset.univ ≤ K := by
    rw [← seatSum_single hW]
    exact hs _ _
  have hcard (U : Finset (Fin n)) : ((U.powersetCard 2).card : ℝ) ≤ 2 ^ n := by
    have h4 : (U.powersetCard 2).card ≤ 2 ^ n := by
      rw [Finset.card_powersetCard]
      refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos ?_)
      exact (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
    exact_mod_cast h4
  have hT (U : Finset (Fin n)) : ∑ S ∈ U.powersetCard 2, seatSum W Finset.univ S ≤ 2 ^ n * K := by
    refine (Finset.sum_le_card_nsmul _ _ K fun S _ => hs _ _).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard U) hK0
  have hT' : ∑ v ∈ others o, seatSum W (others o) {v} ≤ n * K := by
    refine (Finset.sum_le_card_nsmul _ _ K fun S _ => hs _ _).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have key (T : ℝ) (hT0 : 0 ≤ T) (hTK : T ≤ (b ^ 2 / 2 + b / 2) * (2 ^ n + n) * K) :
      pairSum W Finset.univ * (T / (a * pairSum W Finset.univ)) ^ a ≤
        K * ((b ^ 2 / 2 + b / 2) * (2 ^ n + n) * K / (a * c ^ a)) ^ a := by
    refine mul_le_mul h3 (pow_le_pow_left₀ (div_nonneg hT0 (mul_pos ha' h2).le) ?_ a)
      (pow_nonneg (div_nonneg hT0 (mul_pos ha' h2).le) a) hK0
    exact div_le_div₀ (hT0.trans hTK) hTK (mul_pos ha' (pow_pos hc a))
      (mul_le_mul_of_nonneg_left h1 ha'.le)
  have hs0 (U : Finset (Fin n)) : 0 ≤ ∑ S ∈ U.powersetCard 2, seatSum W Finset.univ S :=
    Finset.sum_nonneg fun S _ => seatSum_nonneg h0 _ _
  have hs1 : 0 ≤ ∑ v ∈ others o, seatSum W (others o) {v} :=
    Finset.sum_nonneg fun S _ => seatSum_nonneg h0 _ _
  have hp : (0 : ℝ) ≤ 2 ^ n := by positivity
  have hp' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨h2, key _ (mul_nonneg (by positivity) (hs0 _)) ?_, key _ (add_nonneg
    (mul_nonneg (by positivity) (hs0 _)) (mul_nonneg (by positivity) hs1)) ?_⟩
  · have h4 := mul_le_mul_of_nonneg_left (hT Finset.univ) (by positivity : 0 ≤ b ^ 2 / 2)
    have h5 : 0 ≤ b ^ 2 / 2 * (n * K) := by positivity
    have h6 : 0 ≤ b / 2 * ((2 ^ n + n) * K) := by positivity
    rw [twice]
    nlinarith
  · have h4 := mul_le_mul_of_nonneg_left (hT (others o)) (by positivity : 0 ≤ b ^ 2 / 2)
    have h5 := mul_le_mul_of_nonneg_left hT' (by positivity : 0 ≤ b / 2)
    have h6 : 0 ≤ b ^ 2 / 2 * (n * K) := by positivity
    have h7 : 0 ≤ b / 2 * (2 ^ n * K) := by positivity
    rw [twiceOdd]
    nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
