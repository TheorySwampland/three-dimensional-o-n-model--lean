module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Path
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Noise

/-! Adapted divisions of the time by an increasing clock, positive/insert.md (9): every segment
without its last step has a small part of the clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Finset

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {x : ℕ → Ω → ℝ}

/-- The label of a step: the part of the clock which has passed before the step, in units of
`D / M`. -/
def tick (x : ℕ → Ω → ℝ) (M : ℕ) (D : ℝ) (j : ℕ) (ω : Ω) : Fin (M+1) :=
  ⟨min M ⌊M * (∑ l ∈ range j, x l ω) / D⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem tick_known (hx : ∀ k < K, T.Known k (x k)) (M : ℕ) (D : ℝ) {j : ℕ} (hj : j < K) :
    T.Known j (tick x M D j) := fun ω ω' h => by
  have h₁ : ∑ l ∈ range j, x l ω = ∑ l ∈ range j, x l ω' := sum_congr rfl fun l hl => by
    have hl' := mem_range.mp hl
    exact hx l (by omega) ω ω' (T.anti hl'.le h)
  simp only [tick,h₁]

omit [Fintype Ω] in
theorem tick_mono (h0 : ∀ k ω, 0 ≤ x k ω) (M : ℕ) {D : ℝ} (hD : 0 < D) (ω : Ω) {i j : ℕ} (h : i ≤ j) :
    tick x M D i ω ≤ tick x M D j ω := by
  refine Fin.mk_le_mk.mpr (min_le_min le_rfl (Nat.floor_le_floor ?_))
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hD.le
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h) fun l _ _ => h0 l ω

omit [Fintype Ω] in
theorem tick_fibered (h0 : ∀ k ω, 0 ≤ x k ω) (M : ℕ) {D : ℝ} (hD : 0 < D) (ω : Ω) :
    Fibered fun j => tick x M D j ω := fun _ _ _ hij hjk h =>
  le_antisymm ((tick_mono h0 M hD ω hjk).trans h.ge) (tick_mono h0 M hD ω hij)

omit [Fintype Ω] in
/-- The clock between two steps of one segment. -/
theorem tick_le (h0 : ∀ k ω, 0 ≤ x k ω) {M : ℕ} (hM : 0 < M) {D : ℝ} (hD : 0 < D) {ω : Ω}
    (h : ∑ l ∈ range K, x l ω ≤ D) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K)
    (he : tick x M D i ω = tick x M D j ω) : ∑ l ∈ Ico i j, x l ω ≤ D / M := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  let s (k : ℕ) : ℝ := M * (∑ l ∈ range k, x l ω) / D
  have hs (k : ℕ) : 0 ≤ s k := by
    have : 0 ≤ ∑ l ∈ range k, x l ω := sum_nonneg fun l _ => h0 l ω
    positivity
  have hsM (k : ℕ) (hk : k ≤ K) : s k ≤ M := by
    rw [div_le_iff₀ hD]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h) hM'.le
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hk) fun l _ _ => h0 l ω
  have hf (k : ℕ) (hk : k ≤ K) : min M ⌊s k⌋₊ = ⌊s k⌋₊ :=
    min_eq_right (Nat.floor_le_of_le (hsM k hk))
  have h₁ : ⌊s i⌋₊ = ⌊s j⌋₊ := by
    have h₂ := congrArg Fin.val he
    change min M ⌊s i⌋₊ = min M ⌊s j⌋₊ at h₂
    rwa [hf i (hij.trans hj),hf j hj] at h₂
  have h₂ : s j - s i ≤ 1 := by
    have h₃ := Nat.lt_floor_add_one (s j)
    have h₄ := Nat.floor_le (hs i)
    rw [← h₁] at h₃
    linarith
  have h₃ : ∑ l ∈ Ico i j, x l ω = (s j - s i) * (D/M) := by
    rw [sum_Ico_eq_sub _ hij]
    simp only [s]
    field_simp
  rw [h₃]
  exact mul_le_of_le_one_left (by positivity) h₂

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
