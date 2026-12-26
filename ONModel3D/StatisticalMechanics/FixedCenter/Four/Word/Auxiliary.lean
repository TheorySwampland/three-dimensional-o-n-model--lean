module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Ward
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law

/-! The fixed-radius graph with arbitrary additional angular words.
Its fourth-power comparison and the split form of oneaxis/branch.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory

variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  (χ : E → XY.Charge V) (ξ : J → XY.Charge V)
  {A : E → ℝ} {b : J → ℝ}

def auxiliary (A : E → ℝ) (b : J → ℝ) (p : XY.Charge V) : ℝ :=
  XY.fourier (Sum.elim χ ξ) (Sum.elim A b) p

omit [Fintype E] [Fintype J] in
theorem sum_nonneg (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j) :
    ∀ i : E ⊕ J, 0 ≤ Sum.elim A b i := by
  rintro (e | j)
  · exact hA e
  · exact hb j

theorem auxiliary_nonneg (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j) (p : XY.Charge V) :
    0 ≤ auxiliary χ ξ A b p :=
  XY.fourier_nonneg _ (sum_nonneg hA hb) p

theorem auxiliary_le (A : E → ℝ) (b : J → ℝ) (p : XY.Charge V) :
    auxiliary χ ξ A b p ≤ 1 := XY.Current.fourier_le_one _ _ p

theorem auxiliary_fourth (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j) (p : XY.Charge V) :
    auxiliary χ ξ A b p ^ 4 ≤ auxiliary χ ξ A b (p ^ 2) :=
  XY.fourier_power_le _ (sum_nonneg hA hb) p 2

theorem auxiliary_ibp (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j)
    {D : V → ℝ} {p : XY.Charge V} {n : ℝ} {a : E → ℝ} {d : J → ℝ}
    (hχ : ∀ e, Degree D (χ e) (a e)) (hξ : ∀ j, Degree D (ξ j) (d j))
    (hp : Degree D p n) (hn : 1 ≤ |n|) :
    auxiliary χ ξ A b p ≤
      (∑ e, A e * |a e| / 2 *
        (auxiliary χ ξ A b (p / χ e) + auxiliary χ ξ A b (p * χ e))) +
      ∑ j, b j * |d j| := by
  have hd : ∀ i : E ⊕ J, Degree D (Sum.elim χ ξ i) (Sum.elim a d i) := by
    rintro (e | j)
    · exact hχ e
    · exact hξ j
  have h := ibp (Sum.elim χ ξ) (sum_nonneg hA hb) hd hp hn
  rw [Fintype.sum_sum_type] at h
  refine h.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_))
  have hc : 0 ≤ b j * |d j| / 2 := div_nonneg (mul_nonneg (hb j) (abs_nonneg _)) zero_le_two
  have h₁ := add_le_add (auxiliary_le χ ξ A b (p / ξ j))
    (auxiliary_le χ ξ A b (p * ξ j))
  exact (mul_le_mul_of_nonneg_left h₁ hc).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
