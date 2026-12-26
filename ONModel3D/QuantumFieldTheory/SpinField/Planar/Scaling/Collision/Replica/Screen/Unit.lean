module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Row

/-! Normalize the screened kernel by the two weights of the chain.
Only the excess over one contributes a row cost beyond the total
insertion mass. The two orientations exchange their weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E}
  {r a b : I → ℝ} {J : I → I → ℝ}

def Scale.units (hs : Scale g r a b) (J : I → I → ℝ) : Units I where
  a := a
  b := b
  ha i := (hs.ha i).le
  hb i := (hs.hb i).le
  H i j := max 1 (J i j / (a i * b j))
  one _ _ := le_max_left _ _

theorem Scale.units_le (hs : Scale g r a b) (J : I → I → ℝ) (i j : I) :
    J i j ≤ a i * b j * (hs.units J).H i j :=
  (div_le_iff₀' (mul_pos (hs.ha i) (hs.hb j))).mp (le_max_right _ _)

theorem Scale.units_one_iff (hs : Scale g r a b) (J : I → I → ℝ) (i j : I) :
    (hs.units J).H i j = 1 ↔ J i j ≤ a i * b j := by
  change max 1 (J i j / (a i * b j)) = 1 ↔ _
  rw [max_eq_left_iff,div_le_iff₀ (mul_pos (hs.ha i) (hs.hb j)),one_mul]

/-- The variable w is the weight of the terminal insertion. -/
theorem Bound.right_row (h : Bound g r J) (hr : 0 ≤ r) (hs : Scale g r a b)
    {w : I → ℝ} (hw : 0 ≤ w) {c : ℝ} (hc : 0 ≤ c) (ht : ∑ i, w i * a i * b i ≤ c)
    (ha : Row g w a c) (i : I) :
    ∑ j, (hs.units J).rate w j * (hs.units J).H i j ≤ 3*c := by
  have hai := hs.ha i
  calc
    _ ≤ ∑ j, (w j * a j * b j + J i j * w j * a j / a i) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hbj := hs.hb j
      have hj := div_nonneg (h.nonneg i j) (mul_pos hai hbj).le
      have hm := max_le (le_add_of_nonneg_right hj) (le_add_of_nonneg_left zero_le_one)
      refine (mul_le_mul_of_nonneg_left hm
        (mul_nonneg (mul_nonneg (hw j) (hs.ha j).le) hbj.le)).trans_eq ?_
      rw [mul_add,mul_one]
      congr 1
      field_simp
    _ ≤ c + 2*c := by
      rw [Finset.sum_add_distrib,← Finset.sum_div]
      exact add_le_add ht ((div_le_iff₀ hai).mpr (h.row hr hs.ha hs.plus hw hc ha i))
    _ = _ := by ring

theorem Bound.left_row (h : Bound g r J) (hr : 0 ≤ r) (hs : Scale g r a b)
    {w : I → ℝ} (hw : 0 ≤ w) {c : ℝ} (hc : 0 ≤ c) (ht : ∑ i, w i * a i * b i ≤ c)
    (hb : Row g w b c) (j : I) :
    ∑ i, (hs.units J).rate w i * (hs.units J).H i j ≤ 3*c := by
  have ht' : ∑ i, w i * b i * a i ≤ c :=
    le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)) ht
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    (h.right_row hr hs.swap hw hc ht' hb j)
  change w i * a i * b i * max 1 (J i j / (a i * b j)) =
    w i * b i * a i * max 1 (J j i / (b j * a i))
  rw [h.symm i j,mul_right_comm (w i),mul_comm (a i) (b j)]

theorem Bound.rows (h : Bound g r J) (hr : 0 ≤ r) (hs : Scale g r a b)
    {w : I → ℝ} (hw : 0 ≤ w) {c : ℝ} (hc : 0 ≤ c) (ht : ∑ i, w i * a i * b i ≤ c)
    (ha : Row g w a c) (hb : Row g w b c) : (hs.units J).Rows w (3*c) where
  total := ht.trans (by linarith only [hc])
  right i _ := h.right_row hr hs hw hc ht ha i
  left j _ := h.left_row hr hs hw hc ht hb j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain
end
