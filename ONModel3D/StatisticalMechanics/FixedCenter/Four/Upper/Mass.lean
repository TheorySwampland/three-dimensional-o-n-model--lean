module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Width

/-! Weighted square bounds for the complement of regular sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

def Bins.mass (i : I) : ℝ := atypical M (d.x i) + b.power i / M ^ 2

theorem Bins.mass_nonneg (i : I) : 0 ≤ b.mass i :=
  add_nonneg (atypical_nonneg _ _) (div_nonneg (b.power_nonneg i) (sq_nonneg _))

variable (q : Control d u h M z t L)
include q

theorem Bins.mass_le {E : ℝ} (he : ∑ i, b.power i ≤ E) :
    M * ∑ i, b.mass i ≤ M * tail M d.x + E / M := by
  have hm := q.Mpos
  simp only [Bins.mass, Finset.sum_add_distrib, ← Finset.sum_div, mul_add, tail]
  have eq : M * ((∑ i, b.power i) / M ^ 2) = (∑ i, b.power i) / M := by field_simp
  rw [eq]
  exact add_le_add_right (div_le_div_of_nonneg_right he hm.le) _

theorem Bins.mass_lower (i : I) (hi : ¬ b.Typical i) :
    M ^ 2 ≤ L ^ 16 * b.mass i := by
  have hm := q.Mpos
  have hl := q.Lpos
  have ha := atypical_nonneg M (d.x i)
  have hp := b.power_nonneg i
  by_cases he : b.bin i = 0
  · have hx : ¬ (M / 2 ≤ d.x i ∧ d.x i ≤ 2 * M) :=
      fun h' => hi ⟨h'.1, h'.2, he⟩
    refine le_trans ?_ (le_mul_of_one_le_left (b.mass_nonneg i) (one_le_pow₀ q.one))
    rw [Bins.mass, atypical, ite_eq_right hx]
    exact (le_add_of_nonneg_left (sq_nonneg (d.x i))).trans
      (le_add_of_nonneg_right (by positivity))
  rw [Bins.mass, Bins.power, ite_eq_right he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) (by positivity))
  have hw : M ≤ b.width i * L ^ 4 := (div_le_iff₀ (pow_pos hl 4)).mp
    (b.lower _ (b.mem i))
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hm 2)]
  exact (show M ^ 2 * M ^ 2 = M ^ 4 by ring).trans_le
    ((pow_le_pow_left₀ hm.le hw 4).trans_eq (by ring))

theorem Bins.mass_sq (i : I) (hi : ¬ b.Typical i) :
    d.x i ^ 2 + b.width i ^ 2 + M ^ 2 ≤ 7 * L ^ 16 * b.mass i := by
  have hx : d.x i ^ 2 ≤ 4 * M ^ 2 + atypical M (d.x i) := by
    unfold atypical
    split
    next h₁ => linarith only [pow_le_pow_left₀ (q.basic.x_nonneg i) h₁.2 2]
    next => linarith only [sq_nonneg M]
  have he : d.x i ^ 2 + b.width i ^ 2 + M ^ 2 ≤ 6 * M ^ 2 + b.mass i := by
    rw [Bins.mass]
    linarith only [hx, b.width_sq q i]
  linarith only [he, b.mass_lower q i hi,
    le_mul_of_one_le_left (b.mass_nonneg i) (one_le_pow₀ q.one (n := 16))]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
