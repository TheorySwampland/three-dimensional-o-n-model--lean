module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Tree
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MeanInequalities

/-! Garsia's lemma and Doob's maximal inequality on the finite tree of reports, for a
nonnegative weight which need not be normalized. The products of powers are treated by
Young's inequality and absorption, all sums are finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset

variable {K k : ℕ} {E : Type} {ξ : Record K}

/-- Young's inequality with the exponents r/(r-1) and r. -/
theorem young {r x y : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    r * (x ^ (r-1) * y) ≤ (r-1) * x ^ r + y ^ r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have h1 : 0 < r - 1 := by linarith
  have h2 : 0 < r := by linarith
  have h := Real.young_inequality_of_nonneg (Real.rpow_nonneg hx (r-1)) hy
    (Real.HolderConjugate.conjExponent hr).symm
  rw [Real.conjExponent, ← Real.rpow_mul hx, mul_div_cancel₀ _ h1.ne'] at h
  calc r * (x ^ (r-1) * y) ≤ r * (x ^ r / (r/(r-1)) + y ^ r / r) :=
        mul_le_mul_of_nonneg_left h h2.le
    _ = (r-1) * x ^ r + y ^ r := by field_simp

/-- Young's inequality with a small constant at the first power. -/
theorem young_small {r x y c : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 1 ≤ c) :
    x ^ (r-1) * y ≤ x ^ r / c + c ^ r * y ^ r := by
  have h := young hr hx (mul_nonneg (zero_le_one.trans hc) hy)
  rw [Real.mul_rpow (zero_le_one.trans hc) hy] at h
  have h1 : 0 ≤ x ^ r := Real.rpow_nonneg hx r
  have h2 : 0 ≤ c ^ r * y ^ r := by positivity
  have h3 : 1 ≤ r * c := one_le_mul_of_one_le_of_one_le hr hc
  have h4 : 0 < c := by linarith
  have h5 : (r * c) * (x ^ (r-1) * y) ≤ (r * c) * (x ^ r / c + c ^ r * y ^ r) := by
    have h6 : (r * c) * (x ^ r / c + c ^ r * y ^ r) = r * x ^ r + (r * c) * (c ^ r * y ^ r) := by
      field_simp
    rw [h6]
    nlinarith [mul_le_mul_of_nonneg_right h3 h2]
  exact le_of_mul_le_mul_left h5 (by linarith)

/-- An inequality between block sums survives a nonnegative factor known at the level. -/
theorem sum_mul_le_of_block {a f g : Record K → ℝ} (ha : Known k a) (h0 : ∀ ξ, 0 ≤ a ξ)
    (h : ∀ ξ, ∑ ξ' ∈ block k ξ, f ξ' ≤ ∑ ξ' ∈ block k ξ, g ξ') :
    ∑ ξ, a ξ * f ξ ≤ ∑ ξ, a ξ * g ξ := by
  refine sum_le_of_block (k := k) fun ξ => ?_
  have h1 (f : Record K → ℝ) : ∑ ξ' ∈ block k ξ, a ξ' * f ξ' = a ξ * ∑ ξ' ∈ block k ξ, f ξ' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ' h' => by rw [ha _ _ (mem_block.mp h')]
  rw [h1, h1]
  exact mul_le_mul_of_nonneg_left (h ξ) (h0 ξ)

/-- Garsia's lemma: a sum with adapted nonnegative increments a j against X j is bounded
by the total increment against Y, when Y dominates each X j in the mean. -/
theorem garsia {w Y : Record K → ℝ} {a X : ℕ → Record K → ℝ} {s : Finset ℕ}
    (ha : ∀ j ∈ s, Known j (a j)) (h0 : ∀ j ∈ s, ∀ ξ, 0 ≤ a j ξ)
    (h : ∀ j ∈ s, ∀ ξ, ∑ ξ' ∈ block j ξ, w ξ' * X j ξ' ≤ ∑ ξ' ∈ block j ξ, w ξ' * Y ξ') :
    ∑ ξ, w ξ * ∑ j ∈ s, a j ξ * X j ξ ≤ ∑ ξ, w ξ * ((∑ j ∈ s, a j ξ) * Y ξ) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
  refine Finset.sum_le_sum fun j hj => ?_
  simp only [mul_left_comm (w _)]
  exact sum_mul_le_of_block (ha j hj) (h0 j hj) (h j hj)

/-- The running maximum of a sequence. -/
def running (Z : ℕ → Record K → ℝ) (k : ℕ) (ξ : Record K) : ℝ :=
  (Finset.range (k+1)).sup' ⟨0, by simp⟩ fun l => Z l ξ

theorem le_running {Z : ℕ → Record K → ℝ} {l : ℕ} (h : l ≤ k) : Z l ξ ≤ running Z k ξ :=
  Finset.le_sup' (fun l => Z l ξ) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem running_zero (Z : ℕ → Record K → ℝ) : running Z 0 ξ = Z 0 ξ := by simp [running]

theorem running_succ (Z : ℕ → Record K → ℝ) :
    running Z (k+1) ξ = max (running Z k ξ) (Z (k+1) ξ) := by
  refine le_antisymm (Finset.sup'_le _ _ fun l hl => ?_) (max_le ?_ (le_running le_rfl))
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hl) with h | rfl
    · exact le_max_of_le_left (le_running (Nat.le_of_lt_succ h))
    · exact le_max_right _ _
  · exact Finset.sup'_le _ _ fun l hl =>
      le_running ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans k.le_succ)

theorem known_running {Z : ℕ → Record K → ℝ} (hZ : ∀ l ≤ k, Known l (Z l)) :
    Known k (running Z k) := fun ξ ξ' h =>
  Finset.sup'_congr _ rfl fun l hl => by
    have h1 := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    exact hZ l h1 ξ ξ' (h.mono h1)

/-- The step of the maximal inequality at one record. -/
theorem max_step {p x z : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (p-1) * max x z ^ p - p * (max x z ^ (p-1) * z) ≤ (p-1) * x ^ p - p * (x ^ (p-1) * z) := by
  rcases le_total z x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h]
    have h1 : z ^ (p-1) * z = z ^ p := by
      rw [← Real.rpow_add_one' hz (by linarith), sub_add_cancel]
    rw [h1]
    linarith [young hp.le hx hz]

/-- Doob's maximal inequality for a nonnegative submartingale. -/
theorem doob_submartingale {p : ℝ} (hp : 1 < p) {w : Record K → ℝ} (hw : ∀ ξ, 0 ≤ w ξ)
    {Z : ℕ → Record K → ℝ} (h0 : ∀ k ξ, 0 ≤ Z k ξ) (hZ : ∀ k ≤ K, Known k (Z k))
    (h : ∀ k < K, ∀ ξ, ∑ ξ' ∈ block k ξ, w ξ' * Z k ξ' ≤ ∑ ξ' ∈ block k ξ, w ξ' * Z (k+1) ξ') :
    ∑ ξ, w ξ * running Z K ξ ^ p ≤ (p/(p-1)) ^ p * ∑ ξ, w ξ * Z K ξ ^ p := by
  have hp1 : 0 < p - 1 := by linarith
  have hr (k : ℕ) (ξ : Record K) : 0 ≤ running Z k ξ := (h0 0 ξ).trans (le_running k.zero_le)
  have h1 : ∀ k ≤ K,
      ∑ ξ, w ξ * ((p-1) * running Z k ξ ^ p - p * (running Z k ξ ^ (p-1) * Z k ξ)) ≤ 0 := by
    intro k
    induction k with
    | zero =>
      refine fun _ => Finset.sum_nonpos fun ξ _ => mul_nonpos_of_nonneg_of_nonpos (hw ξ) ?_
      rw [running_zero, ← Real.rpow_add_one' (h0 0 ξ) (by linarith), sub_add_cancel]
      linarith [Real.rpow_nonneg (h0 0 ξ) p]
    | succ k ih =>
      intro hk
      have h2 := sum_mul_le_of_block (a := fun ξ => p * running Z k ξ ^ (p-1))
        ((known_running fun l hl => hZ l (by omega)).comp fun x => p * x ^ (p-1))
        (fun ξ => mul_nonneg (by linarith) (Real.rpow_nonneg (hr k ξ) _)) (h k hk)
      have h3 := Finset.sum_le_sum fun ξ (_ : ξ ∈ univ) =>
        mul_le_mul_of_nonneg_left (max_step hp (hr k ξ) (h0 (k+1) ξ)) (hw ξ)
      simp only [← running_succ] at h3
      refine h3.trans (le_trans ?_ (ih (by omega)))
      have h4 (z : Record K → ℝ) :
          ∑ ξ, w ξ * ((p-1) * running Z k ξ ^ p - p * (running Z k ξ ^ (p-1) * z ξ)) =
          ∑ ξ, w ξ * ((p-1) * running Z k ξ ^ p) -
            ∑ ξ, p * running Z k ξ ^ (p-1) * (w ξ * z ξ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ξ _ => by ring
      rw [h4, h4]
      linarith
  have h5 : ∑ ξ, w ξ * (((p-1)/p) * (running Z K ξ ^ p - (p/(p-1)) ^ p * Z K ξ ^ p)) ≤
      ∑ ξ, w ξ * ((p-1) * running Z K ξ ^ p - p * (running Z K ξ ^ (p-1) * Z K ξ)) := by
    refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (hw ξ)
    have h6 := young hp.le (hr K ξ) (mul_nonneg (by positivity : 0 ≤ p/(p-1)) (h0 K ξ))
    rw [Real.mul_rpow (by positivity) (h0 K ξ)] at h6
    have h7 : p * (running Z K ξ ^ (p-1) * Z K ξ) =
        ((p-1)/p) * (p * (running Z K ξ ^ (p-1) * (p/(p-1) * Z K ξ))) := by field_simp
    rw [h7]
    have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (p-1)/p)
    have h9 : (p-1) * running Z K ξ ^ p = ((p-1)/p) * (p * running Z K ξ ^ p) := by field_simp
    rw [h9]
    nlinarith [h8]
  have h10 := h5.trans (h1 K le_rfl)
  simp only [mul_left_comm (w _), ← Finset.mul_sum] at h10
  have h11 := nonpos_of_mul_nonpos_right h10 (by positivity : 0 < (p-1)/p)
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (w _), ← Finset.mul_sum] at h11
  linarith

variable [NormedAddCommGroup E]

/-- The maximal function of a martingale. -/
def maximal (d : Fin K → Record K → E) (ξ : Record K) : ℝ :=
  (Finset.range (K+1)).sup' ⟨0, by simp⟩ fun k => ‖partialSum d k ξ‖

theorem le_maximal (d : Fin K → Record K → E) (h : k ≤ K) : ‖partialSum d k ξ‖ ≤ maximal d ξ :=
  le_running (Z := fun k ξ => ‖partialSum d k ξ‖) h

theorem maximal_nonneg (d : Fin K → Record K → E) : 0 ≤ maximal d ξ :=
  (norm_nonneg _).trans (le_maximal d K.zero_le)

/-- Doob's maximal inequality for a martingale. -/
theorem doob [NormedSpace ℝ E] {p : ℝ} (hp : 1 < p) {w : Record K → ℝ} (hw : ∀ ξ, 0 ≤ w ξ)
    {d : Fin K → Record K → E} (hd : Difference w d) :
    ∑ ξ, w ξ * maximal d ξ ^ p ≤ (p/(p-1)) ^ p * ∑ ξ, w ξ * ‖partialSum d K ξ‖ ^ p := by
  refine doob_submartingale hp hw (Z := fun k ξ => ‖partialSum d k ξ‖)
    (fun _ _ => norm_nonneg _) (fun k _ => (adapted_partialSum hd.known).comp norm) fun k hk ξ => ?_
  have h1 : ∑ ξ' ∈ block k ξ, w ξ' • partialSum d (k+1) ξ' =
      ∑ ξ' ∈ block k ξ, w ξ' • partialSum d k ξ := by
    simp only [partialSum_step d hk, smul_add, Finset.sum_add_distrib, hd.centred ⟨k, hk⟩ ξ,
      add_zero]
    exact Finset.sum_congr rfl fun ξ' h' => by
      rw [adapted_partialSum hd.known _ _ (mem_block.mp h')]
  have h2 : ∑ ξ' ∈ block k ξ, w ξ' * ‖partialSum d k ξ'‖ =
      ‖∑ ξ' ∈ block k ξ, w ξ' • partialSum d (k+1) ξ'‖ := by
    rw [h1, ← Finset.sum_smul, norm_smul, Real.norm_of_nonneg (Finset.sum_nonneg fun ξ' _ => hw ξ'),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun ξ' h' => by
      rw [adapted_partialSum hd.known _ _ (mem_block.mp h')]
  rw [h2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ' _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw ξ')]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
