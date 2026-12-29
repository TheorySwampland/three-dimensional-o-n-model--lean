module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Cost

/-! An even inner word either is neutral or has surplus at least two.
One constant therefore controls the centered reading in both cases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Collision Stable
open Collision.Group.Word (Bound)
open Crossing.Unitarity.Word (price)

theorem difference {I J : Type} (p n : List I) (a b : List J) {C : ℝ}
    (hc : 0 ≤ C) (hn : p.length ≤ n.length) (he : _root_.Even (n.length+p.length)) :
    ∃ C' ≥ (0:ℝ), ∀ (F : Data (I ⊕ J)) (t : ℝ), 0 < t → t ≤ 1 → Result F →
      PairBound F C t p n a b → PairBound F C t p n b a →
      (∀ (p' n' : List I) (a' b' : List J), a'.length = b'.length →
        Bound F (p'.map Sum.inl) (n'.map Sum.inl) (a'.map Sum.inr) (b'.map Sum.inr)) →
      |(F (p.map Sum.inl ++ a.map Sum.inr) (n.map Sum.inl ++ b.map Sum.inr)).re -
        (F (p.map Sum.inl) (n.map Sum.inl)).re * (F (a.map Sum.inr) (b.map Sum.inr)).re| ≤ C' * t^2 := by
  let A := price C (p.length+a.length)
  let B : ℝ := p.length * b.length * C * price C (p.length-1+a.length)
  have hA : 0 ≤ A := by unfold A price; positivity
  have hC' : 0 ≤ max A B := hA.trans (le_max_left _ _)
  refine ⟨max A B, hC', ?_⟩
  intro F t ht hu hf hp hp' hb
  by_cases hpn : n.length = p.length
  · by_cases hab : a.length = b.length
    · exact (connected hf hp hp' hc ht hu hpn hab (hb p n a b hab)).trans
        (mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg _))
    have hz₀ : F (a.map Sum.inr) (b.map Sum.inr) = 0 :=
      hf.symmetric.neutral _ _ (by simpa only [List.length_map] using hab)
    have hz : F (p.map Sum.inl ++ a.map Sum.inr) (n.map Sum.inl ++ b.map Sum.inr) = 0 := by
      apply hf.symmetric.neutral
      simp only [List.length_append, List.length_map, hpn]
      omega
    rw [hz, hz₀, Complex.zero_re, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg hC' (sq_nonneg _)
  have hz : F (p.map Sum.inl) (n.map Sum.inl) = 0 :=
    hf.symmetric.neutral _ _ (by simpa only [List.length_map] using Ne.symm hpn)
  rw [hz, Complex.zero_re, zero_mul, sub_zero, abs_of_nonneg (hf.nonneg _ _)]
  have hk : 2 ≤ n.length-p.length := by
    obtain ⟨m, hm⟩ := he
    omega
  have hpow : t^(n.length-p.length) ≤ t^2 := by
    calc
      _ = t^2 * t^(n.length-p.length-2) := by
        rw [← pow_add, show 2+(n.length-p.length-2) = n.length-p.length by omega]
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ ht.le hu)
  have h := surplus hf hp hc ht hu (k := n.length-p.length) (by omega)
  exact (h.trans (mul_le_mul_of_nonneg_left hpow hA)).trans
    (mul_le_mul_of_nonneg_right (le_max_left A B) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
