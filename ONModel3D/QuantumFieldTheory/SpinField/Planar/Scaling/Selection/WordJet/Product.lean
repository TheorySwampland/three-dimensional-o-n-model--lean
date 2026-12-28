module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluation of a growing word on the common good event. Combining the
one-leg error and the omitted triangle in a single induction avoids any
cutoff-dependent constant raised to the length of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries

variable {I R : Type*} [CommRing R] {N : RingSeminorm R} {m : ℕ} {r δ : ℝ}

theorem prod_le (hN : N 1 ≤ 1) (s : Finset I) (f : I → R) {B : I → ℝ}
    (hf : ∀ i ∈ s, N (f i) ≤ B i) :
    N (∏ i ∈ s, f i) ≤ ∏ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have h := hf i (mem_insert_self i s)
    exact (map_mul_le_mul _ _ _).trans (mul_le_mul h (ih (fun j hj =>
      hf j (mem_insert_of_mem hj))) (apply_nonneg _ _) ((apply_nonneg _ _).trans h))

theorem sub_add_bound (N : RingSeminorm R) (a b : R) :
    N a ≤ N (a - b) + N b := by
  simpa using map_add_le_add N (a-b) b

/-- One simultaneous replacement for each factor. For the joint density
the target factor includes the ratio of the two original laws. -/
theorem read_product (hN : N 1 ≤ 1) (hr : 1 ≤ r)
    (hδ : (r⁻¹)^(m+1) ≤ δ) (hu : δ ≤ 1) (s : Finset I)
    (f : I → PowerSeries R) (t : I → R) (B : I → ℝ)
    (hB : ∀ i ∈ s, radius N m r (f i) ≤ B i)
    (ht : ∀ i ∈ s, N (t i - read m (f i)) ≤ δ) :
    N ((∏ i ∈ s, t i) - read m (∏ i ∈ s, f i)) ≤
      δ * ∏ i ∈ s, (1 + 2 * B i) := by
  classical
  have hd : 0 ≤ δ := (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hr)) _).trans hδ
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    let P := ∏ j ∈ s, (1 + 2 * B j)
    let T := ∏ j ∈ s, t j
    let F := ∏ j ∈ s, f j
    have hb j (hj : j ∈ insert i s) : 0 ≤ B j := (apply_nonneg _ _).trans (hB j hj)
    have hb' j (hj : j ∈ insert i s) := (read_le_radius N m hr (f j)).trans (hB j hj)
    have hF : radius N m r F ≤ P := by
      refine prod_le (by simpa using hN) s f fun j hj => ?_
      exact (hB j (mem_insert_of_mem hj)).trans (by linarith only [hb j (mem_insert_of_mem hj)])
    have hT : N T ≤ P := by
      refine prod_le hN s t fun j hj => ?_
      have hj' : j ∈ insert i s := mem_insert_of_mem hj
      exact (sub_add_bound N _ (read m (f j))).trans
        ((add_le_add (ht j hj') (hb' j hj')).trans (by linarith only [hu, hb j hj']))
    have hi' := mem_insert_self i s
    have hih : N (T - read m F) ≤ δ * P :=
      ih (fun j hj => hB j (mem_insert_of_mem hj)) (fun j hj => ht j (mem_insert_of_mem hj))
    have h₁ : N ((t i - read m (f i)) * T) ≤ δ * P :=
      (map_mul_le_mul _ _ _).trans (mul_le_mul (ht i hi') hT (apply_nonneg _ _) hd)
    have h₂ : N (read m (f i) * (T - read m F)) ≤ B i * (δ * P) :=
      (map_mul_le_mul _ _ _).trans (mul_le_mul (hb' i hi') hih (apply_nonneg _ _) (hb i hi'))
    have h₃ : N (read m (f i) * read m F - read m (f i * F)) ≤ δ * (B i * P) :=
      (read_mul_error N m hr _ _).trans
        (mul_le_mul hδ (mul_le_mul (hB i hi') hF (apply_nonneg _ _) (hb i hi'))
          (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hd)
    rw [prod_insert hi, prod_insert hi, prod_insert hi]
    change N (t i * T - read m (f i * F)) ≤ δ * ((1 + 2 * B i) * P)
    rw [show t i * T - read m (f i * F) = (t i - read m (f i)) * T +
      read m (f i) * (T - read m F) + (read m (f i) * read m F - read m (f i * F)) by ring]
    exact (map_add_le_add N _ _).trans
      ((add_le_add ((map_add_le_add N _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

/-- A pointwise bound for a coefficient on the exceptional set. Only the
fixed power d is charged to the common bound A for positive degrees. -/
theorem coeff_product (hN : N 1 ≤ 1) (s : Finset I) (f : I → PowerSeries R)
    (Z : I → ℝ) {A : ℝ} (hA : 1 ≤ A)
    (hz : ∀ i ∈ s, N (coeff 0 (f i)) ≤ Z i)
    (hp : ∀ i ∈ s, (∑ d ∈ range m, N (coeff (d+1) (f i))) ≤ A)
    {d : ℕ} (hd : d ≤ m) :
    N (coeff d (∏ i ∈ s, f i)) ≤ A^d * ∏ i ∈ s, (Z i + 1) := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hb (i) (hi : i ∈ s) : radius N m A⁻¹ (f i) ≤ Z i + 1 := by
    rw [radius_eq, sum_range_succ', abs_of_pos (inv_pos.mpr ha), pow_zero, mul_one, add_comm]
    refine add_le_add (hz i hi) ?_
    calc
      _ ≤ ∑ j ∈ range m, N (coeff (j+1) (f i)) * A⁻¹ := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
        rw [pow_succ]
        exact mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hA))
      _ ≤ 1 := by
        rw [← sum_mul, ← div_eq_mul_inv, div_le_one ha]
        exact hp i hi
  have h := (coeff_le_radius N m A⁻¹ hd (∏ i ∈ s, f i)).trans
    (prod_le (by simpa using hN) s f hb)
  rwa [abs_of_pos (inv_pos.mpr ha), inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos ha _),
    mul_comm _ (A ^ d)] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
