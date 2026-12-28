module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Loss
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.Linarith

/-! # A common finite grid for the projected coefficients -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

variable {T d : ℝ}

abbrev Bin (T d : ℝ) := Fin (⌊T/d⌋₊+1)

def bucket (T d : ℝ) (a : ℝ) : Bin T d :=
  ⟨min ⌊a/d⌋₊ ⌊T/d⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩

def value (i : Bin T d) : ℝ := i.val * d

theorem measurable_bucket (T d : ℝ) : Measurable (bucket T d) :=
  (measurable_of_countable (fun n : ℕ =>
    (⟨min n ⌊T/d⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩ : Bin T d))).comp
      (measurable_id.div_const d).nat_floor

theorem bucket_error (hd : 0 < d) {a : ℝ} (ha : a ∈ Set.Icc 0 T) :
    |a - value (bucket T d a)| ≤ d := by
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ha.1 hd.le))
  have hh := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (a/d))
  have hm := Nat.floor_mono (div_le_div_of_nonneg_right ha.2 hd.le)
  simp only [value,bucket,min_eq_left hm]
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hh]

abbrev Codes (n : ℕ) (T d : ℝ) := Fin n → Bin T d

def count (n : ℕ) (T d : ℝ) := Fintype.card (Codes n T d)

theorem bin_error (hn : 0 < (n:ℝ)) (hd : 0 < d) (f g : Fin n → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc 0 T) (hg : ∀ i, g i ∈ Set.Icc 0 T) :
    |(n:ℝ)⁻¹ * (∑ i, f i * g i) -
      (n:ℝ)⁻¹ * (∑ i, f i * value (bucket T d (g i)))| ≤ T*d := by
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hn),← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hn).le).trans ?_
  have ht (i) : |f i * g i - f i * value (bucket T d (g i))| ≤ T*d := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (hf i).1]
    exact mul_le_mul (hf i).2 (bucket_error hd (hg i)) (abs_nonneg _) ((hf i).1.trans (hf i).2)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ht i)
    (inv_pos.mpr hn).le).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hn.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
