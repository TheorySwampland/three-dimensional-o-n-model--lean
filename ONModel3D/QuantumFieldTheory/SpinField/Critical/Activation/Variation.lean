module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Mixture
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Differentiate the retained-subset expectation at fixed activation
intensity, then use the deletion estimate as in os/vector/activate.md
between (4) and (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation


variable {α : Type} [DecidableEq α] {A S : Finset α} {x : α}

variable {Z : Finset α → ℝ} {s B θ : ℝ}

theorem mix_deriv (A : Finset α) (Z : Finset α → ℝ) (s θ : ℝ) (F : Finset α → ℝ) :
    HasDerivAt (fun t => mix A Z s t F)
      (∑ S ∈ A.powerset, s^S.card * Z S *
        ∑ x ∈ S, thin (S.erase x) θ (fun U => F (insert x U) - F U)) θ :=
  HasDerivAt.fun_sum (u := A.powerset) fun S _ =>
    (thin_deriv S θ F).const_mul (s^S.card * Z S)

theorem InsertionBound.deriv_le (hb : InsertionBound A Z B)
    (hz : ∀ U ⊆ A, 0 < Z U) (hB : 0 ≤ B) (hs : 0 ≤ s) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (F : Finset α → ℝ) (G : α → Finset α → ℝ)
    (hg : ∀ x ∈ A, ∀ U ⊆ A, 0 ≤ G x U)
    (hd : ∀ x ∈ A, ∀ U ⊆ A, x ∉ U → F (insert x U) - F U ≤ G x U) :
    deriv (fun t => mix A Z s t F) θ ≤
      s * B * mix A Z s θ (fun T => ∑ x ∈ A, G x T) := by
  rw [(mix_deriv _ _ _ _ _).deriv]
  refine le_trans ?_ (hb.delete_mix hz hB hs hθ G hg)
  apply Finset.sum_le_sum
  intro S hS
  have ha := Finset.mem_powerset.mp hS
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hs _) (hz S ha).le)
  apply Finset.sum_le_sum
  intro x hx
  apply thin_mono hθ
  intro U hu
  exact hd x (ha hx) U ((hu.trans (Finset.erase_subset x S)).trans ha)
    (notMem_of_subset_erase hu)

/-- A common endpoint estimate for both differentiations. -/
theorem variation_le {f : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hd : ∀ t ∈ Set.Icc a b, deriv f t ≤ C) :
    f b - f a ≤ C * (b-a) := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hab
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Set.Ioo_subset_Icc_self ht)).differentiableWithinAt)
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp (he.ge.trans (hd t (Set.Ioo_subset_Icc_self ht)))

theorem InsertionBound.mix_le (hb : InsertionBound A Z B)
    (hz : ∀ U ⊆ A, 0 < Z U) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (F : Finset α → ℝ) (G : α → Finset α → ℝ)
    (hg : ∀ x ∈ A, ∀ U ⊆ A, 0 ≤ G x U)
    (hd : ∀ x ∈ A, ∀ U ⊆ A, x ∉ U → F (insert x U) - F U ≤ G x U)
    {C : ℝ} (hu : ∀ θ ∈ Set.Icc (0:ℝ) 1,
      s * B * mix A Z s θ (fun T => ∑ x ∈ A, G x T) ≤ C) :
    mix A Z s 1 F ≤ mass A Z s * F ∅ + C := by
  have hh := variation_le (f := fun t => mix A Z s t F) zero_lt_one
    (fun t _ => (mix_deriv _ _ _ _ _).differentiableAt)
    (fun t ht => (hb.deriv_le hz hB hs ht F G hg hd).trans (hu t ht))
  rw [sub_zero,mul_one,mix_zero] at hh
  exact (sub_le_iff_le_add'.mp hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
