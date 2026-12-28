module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Progress

/-! A single dyadic path for both magnetic columns. The recurrence
uses the critical dimension. The weight in the local class may use
any larger exponent, for example one that also covers the heated
two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Heat.Geometry Set
open QFTInfra.Foundation (Config)

def dilation (k j : ℕ) : ℝ := 2^k / 2^j

theorem dilation_pos (k j : ℕ) : 0 < dilation k j := by unfold dilation; positivity

theorem dilation_prefix {j k : ℕ} (hj : j ≤ k) : dilation k j = 2^(k-j) :=
  (pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hj).symm

variable {N : ℕ} {s b Δ κ : ℝ} {P : FieldLaw 2} {j k : ℕ}

namespace Table

/-- The factor from the old leg weights multiplies the entire
column before the two polynomials are applied. -/
def column (a : Table N s) (A : Finset (Fin (2*a.n))) (i : Fin (2*a.n))
    (k : ℕ) (Δ κ : ℝ) (f : Config 2 (2*a.n) → ℝ) (j : ℕ) : ℝ :=
  let t := dilation k j
  (t ^ (Δ * A.card) * weight a.d κ) * f (enlarge a.x A i t)

variable {a : Table N s} {A : Finset (Fin (2*a.n))} {i : Fin (2*a.n)}

theorem last (a : Table N s) (A : Finset (Fin (2*a.n))) (i : Fin (2*a.n))
    (k : ℕ) (P : FieldLaw 2) (Δ κ : ℝ) :
    a.column A i k Δ κ (a.marked P) k - a.column A i k Δ κ (a.plain P) k =
      a.value P κ := by
  have he : enlarge a.x A i 1 = a.x := by
    funext j
    unfold enlarge
    split
    · rw [one_smul,add_sub_cancel]
    rfl
  simp only [column,dilation_prefix (le_refl k),Nat.sub_self,pow_zero,he,Real.one_rpow,
    one_mul,value,mul_sub]

theorem prefix_bound (he : Isolated a.x A s b) (hi : i ∈ A)
    (hs : 1 < s) (hb : 0 < b) (hu : 2 ≤ s ^ b) (hκ : 0 ≤ κ) (hΔ : Δ ≤ κ)
    (ht : dilation k j ∈ Icc (s ^ (2*b)) (s ^ (3*b))) :
    |a.column A i k Δ κ (a.marked P) j - a.column A i k Δ κ (a.plain P) j| ≤
      ((2:ℝ) ^ κ) ^ (2*N) * |(sample he hi hs hb hu ht).value P κ| := by
  have ht' := (Real.one_le_rpow hs.le (show 0 ≤ 2*b by positivity)).trans ht.1
  have hgap := Real.rpow_le_rpow_of_exponent_le ht'
    (mul_le_mul_of_nonneg_right hΔ (Nat.cast_nonneg A.card : (0:ℝ) ≤ _))
  have hw := weight_pos a.factors κ
  dsimp only [column]
  rw [← mul_sub]
  refine le_trans ?_ (sample_value (P := P) he hi hs hb hu ht hκ)
  rw [abs_mul,abs_of_pos (mul_pos (Real.rpow_pos_of_pos (dilation_pos _ _) _) hw),abs_mul,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos (dilation_pos _ _) _) hw)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgap hw.le) (abs_nonneg _)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
