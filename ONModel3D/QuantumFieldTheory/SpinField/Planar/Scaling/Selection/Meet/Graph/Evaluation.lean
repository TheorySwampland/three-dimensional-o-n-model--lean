module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Matrix
import Mathlib.Tactic.Ring

/-! Template inversion at a fixed truncation order and finite depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open PowerSeries

variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ} {r d K L : ℝ}
    {F B : Matrix I I (PowerSeries ℝ)} {A G : Matrix I I ℝ}

/-- The Taylor polynomial in the displacement evaluated in each template
entry. The evaluation is additive. Its failure to be multiplicative is
the omitted triangle of degrees. -/
def evaluate (m : ℕ) (F : Matrix I I (PowerSeries ℝ)) := F.map (WordJet.read m)

omit [DecidableEq I] in
private theorem read_sum (m : ℕ) (f : I → PowerSeries ℝ) :
    WordJet.read m (∑ i, f i) = ∑ i, WordJet.read m (f i) := by
  simp only [WordJet.read, map_sum]
  rw [sum_comm]

omit [DecidableEq I] [Fintype I] in
theorem Entries.evaluate_bound (hr : 1 ≤ r) (h : Entries (radius realNorm m r) F L) :
    Entries realNorm (evaluate m F) L :=
  fun i j => (read_le_radius realNorm m hr _).trans (h i j)

private theorem evaluate_mul (hF : F * B = 1) (hr : 1 ≤ r)
    (hd : (r⁻¹) ^ (m+1) ≤ d) (hf : Entries (radius realNorm m r) F K)
    (hb : Entries (radius realNorm m r) B L) :
    Entries realNorm (1 - evaluate m F * evaluate m B) (Fintype.card I * (d * (K*L))) := by
  intro i j
  have hsum : (1 : Matrix I I ℝ) i j = ∑ k, WordJet.read m (F i k * B k j) := by
    rw [← read_sum, ← Matrix.mul_apply, hF]
    by_cases hi : i = j <;> simp [Matrix.one_apply, hi, WordJet.read, coeff_one]
  rw [Matrix.sub_apply, hsum, Matrix.mul_apply, ← sum_sub_distrib, realNorm_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => d*(K*L)) ?_).trans_eq
    (by rw [sum_const, card_univ, nsmul_eq_mul])
  intro k _
  rw [abs_sub_comm]
  have he := read_mul_error realNorm m hr (F i k) (B k j)
  have hd' := (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hr)) _).trans hd
  exact he.trans (mul_le_mul hd (mul_le_mul (hf i k) (hb k j) (apply_nonneg _ _)
    ((apply_nonneg _ _).trans (hf i k))) (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hd')

/-- Recover a template inverse after the common-depth change of base.
Both the stationary correction and the truncation loss are multiplied
by fixed constants, independent of the number of cuts. -/
theorem inverse_read (hF : F * B = 1) (hA : G * A = 1)
    (hr : 1 ≤ r) (hd : (r⁻¹) ^ (m+1) ≤ d)
    (hf : Entries (radius realNorm m r) F K) (hb : Entries (radius realNorm m r) B L)
    (hg : Entries realNorm G L) (he : Entries realNorm (evaluate m F - A) d) :
    Entries realNorm (G - evaluate m B)
      ((Fintype.card I:ℝ)^2 * L^2 * (1+K) * d) := by
  have hsum := (evaluate_mul hF hr hd hf hb).add (he.mul (hb.evaluate_bound hr))
  have ht := hg.mul hsum
  have hi : G * ((1 - evaluate m F * evaluate m B) +
      (evaluate m F - A) * evaluate m B) = G - evaluate m B := by
    rw [sub_mul, sub_add_sub_cancel, mul_sub, mul_one, ← mul_assoc, hA, one_mul]
  rw [hi] at ht
  intro i j
  exact (ht i j).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
