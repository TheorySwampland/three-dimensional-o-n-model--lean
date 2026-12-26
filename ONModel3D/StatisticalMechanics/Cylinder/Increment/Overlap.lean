module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Grid

/-! Normalized overlap counts and the horizontal sum with square-window weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

def weight (M : ℕ) (x : Square L) : ℝ := (copies M x).card / (M : ℝ)^2

theorem weight_nonneg (M : ℕ) (x : Square L) : 0 ≤ weight M x := by
  unfold weight
  positivity

theorem weight_le (hm : 0 < M) (hM : M ≤ L.val) (x : Square L) : weight M x ≤ 1 := by
  rw [weight,div_le_iff₀ (by positivity : 0 < (M : ℝ)^2),one_mul]
  exact_mod_cast copies_le hM x

theorem deficit_le (hm : 0 < M) (x : Square L) :
    1-weight M x ≤ 4/M * radius x := by
  have h : ((M-2*radius x : ℕ) : ℝ)^2 ≤ (copies M x).card := by
    exact_mod_cast le_copies M x
  have hp : (0:ℝ) < M := Nat.cast_pos.mpr hm
  by_cases he : 2*radius x ≤ M
  · rw [Nat.cast_sub he,Nat.cast_mul,Nat.cast_ofNat] at h
    unfold weight
    field_simp
    linarith only [h,sq_nonneg (radius x : ℝ)]
  · apply (sub_le_self _ (weight_nonneg M x)).trans
    have ht : (M : ℝ) ≤ 2 * radius x := by exact_mod_cast (le_of_not_ge he)
    field_simp
    linarith only [hp,ht]

theorem window_weight (N L : ℕ+) (β : ℝ) (M : ℕ) (a : ℕ →₀ ℝ) :
    window N β (place (M := M) L) a = ∑ x, weight M x * read N L β x a := by
  let p (z : Grid M × Grid M) := place L z.2 - place L z.1
  let f (z : Grid M × Grid M) := read N L β (p z) a
  rw [window, ← Fintype.sum_prod_type f,← Finset.sum_fiberwise Finset.univ p f,
    Finset.sum_div,card_grid,Nat.cast_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : (∑ z ∈ Finset.univ with p z = x, f z) =
      ∑ _ ∈ copies M x, read N L β x a := by
    refine Finset.sum_congr rfl fun z hz => ?_
    exact congrArg (fun w => read N L β w a) (Finset.mem_filter.mp hz).2
  rw [he,Finset.sum_const,nsmul_eq_mul,weight,div_mul_eq_mul_div]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
