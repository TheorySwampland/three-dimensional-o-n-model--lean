module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Variation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Pressure derivative in os/vector/activate.md (5). Cancel the
factor 1+sF at the differentiated index, leaving the sum over subsets
not containing that index. In the upper estimate the omitted terms
are nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation


variable {α : Type} [DecidableEq α] {A S : Finset α} {x : α}

variable {Z : Finset α → ℝ} {L : α → Finset α → ℝ} {s C : ℝ}

theorem mass_deriv (A : Finset α) (Z : Finset α → ℝ) (s : ℝ) :
    HasDerivAt (mass A Z)
      (∑ S ∈ A.powerset, ∑ x ∈ S, s^(S.erase x).card * Z S) s := by
  unfold mass
  apply HasDerivAt.fun_sum
  intro S _
  have he : (∑ x ∈ S, s^(S.erase x).card * Z S) =
      (S.card * s^(S.card - 1) * 1) * Z S := by
    rw [Finset.sum_congr rfl (g := fun _ => s^(S.card-1) * Z S)
      (fun x hx => by rw [Finset.card_erase_of_mem hx]),Finset.sum_const,nsmul_eq_mul]
    ring
  rw [he]
  exact ((hasDerivAt_id' s).fun_pow S.card).mul_const (Z S)

theorem mass_deriv_le (hz : ∀ U ⊆ A, 0 < Z U)
    (hL : ∀ x ∈ A, ∀ U ⊆ A, 0 ≤ L x U)
    (he : ∀ x ∈ A, ∀ U ⊆ A, x ∉ U → Z (insert x U) = Z U * L x U)
    (hs : 0 ≤ s) : deriv (mass A Z) s ≤ ∑ x ∈ A, mix A Z s 1 (L x) := by
  rw [(mass_deriv _ _ _).deriv,sum_marked]
  apply Finset.sum_le_sum
  intro x hx
  rw [mix_one]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powerset_mono.mpr (Finset.erase_subset x A)) ?_)
  · apply Finset.sum_le_sum
    intro U hU
    have ht := Finset.mem_powerset.mp hU
    have ha := ht.trans (Finset.erase_subset _ _)
    have hn := notMem_of_subset_erase ht
    rw [Finset.erase_insert hn,he x hx U ha hn,mul_assoc]
  · intro U hU _
    have ha := Finset.mem_powerset.mp hU
    exact mul_nonneg (mul_nonneg (pow_nonneg hs _) (hz U ha).le) (hL x hx U ha)

theorem mass_le_exp (hz : ∀ U ⊆ A, 0 < Z U) (h0 : Z ∅ = 1)
    (hL : ∀ x ∈ A, ∀ U ⊆ A, 0 ≤ L x U)
    (he : ∀ x ∈ A, ∀ U ⊆ A, x ∉ U → Z (insert x U) = Z U * L x U)
    (hs : 0 < s) (hu : ∀ t ∈ Set.Icc (0:ℝ) s, ∀ x ∈ A,
      mix A Z t 1 (L x) ≤ mass A Z t * (L x ∅ + C)) :
    mass A Z s ≤ Real.exp (s * (∑ x ∈ A, L x ∅) + C * s * A.card) := by
  let P := fun t => Real.log (mass A Z t)
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) s) :
      HasDerivAt P (deriv (mass A Z) t / mass A Z t) t :=
    (mass_deriv A Z t).differentiableAt.hasDerivAt.log (mass_pos hz ht.1).ne'
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) s) :
      deriv P t ≤ ∑ x ∈ A, (L x ∅ + C) := by
    rw [(hd t ht).deriv,div_le_iff₀ (mass_pos hz ht.1),mul_comm,Finset.mul_sum]
    exact (mass_deriv_le hz hL he ht.1).trans (Finset.sum_le_sum (hu t ht))
  have hj := variation_le hs (fun t ht => (hd t ht).differentiableAt) hb
  dsimp only [P] at hj
  rw [mass_zero,h0,Real.log_one,sub_zero,sub_zero,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul] at hj
  exact (Real.exp_log (mass_pos hz hs.le)).symm.le.trans
    (Real.exp_le_exp.mpr (hj.trans_eq (by ring)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
