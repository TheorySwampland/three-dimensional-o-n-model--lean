module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Frozen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Window
import Mathlib.Algebra.Order.Star.Real

/-! The rows of the replies are bounded by the cumulants of the next order which are
frozen at the phases, by the replies to the drift, and by the change within one phase.
slow/triangle.md (3), (4), positive/single.md, the section on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V Z C : Type} [Fintype V] [DecidableEq V] [Fintype Z] [Fintype C] [DecidableEq C]
  {K m : ℕ}

omit [DecidableEq V] in
/-- The rows of replies which are the kernel at the observed site times a small gain, plus a part
with a small square norm. -/
theorem norm_replies_le (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ) {w γ : Fin K → ℝ} {l : ℝ}
    (hl : 0 ≤ l) (hw : ∀ k, (w k * γ k) ^ 2 ≤ l / m) (κ : ℕ → Matrix (V × Z) C ℝ) (stop : C → ℕ)
    (alive : Fin K × Z → Prop) [DecidablePred alive] (T : Fin m → Matrix (V × Z) C ℝ)
    (hT : ∀ x u z c, (step (x,u)).val < stop c → alive (step (x,u),z) →
      T u (x,z) c = κ (start x u) (x,z) c) (δ R : Matrix (Fin K × Z) C ℝ)
    (hR : ∀ p c, R p c = if p.1.val < stop c ∧ alive p then
      w p.1 * (γ p.1 * κ p.1.val ((step.symm p.1).1,p.2) c + δ p c) else 0) :
    norm 4 R ≤ √2 * √(l * ((∑ u, norm 4 (T u) ^ 2) / m)) +
      norm 2 (rowsAt step (fun k => w k * γ k) κ stop alive -
        rowsStart step start (fun k => w k * γ k) κ stop alive) +
      norm 2 (Matrix.of fun p c => if p.1.val < stop c ∧ alive p then w p.1 * δ p c else 0) := by
  have h1 : R = rowsAt step (fun k => w k * γ k) κ stop alive +
      Matrix.of fun p c => if p.1.val < stop c ∧ alive p then w p.1 * δ p c else 0 := by
    refine Matrix.ext fun p c => ?_
    rw [Matrix.add_apply, hR, rowsAt, of_apply, of_apply]
    split_ifs
    · ring
    · rw [add_zero]
  rw [h1]
  refine (Schatten.norm_add_le (by norm_num) _ _).trans (add_le_add
    (norm_rowsAt_le step start hl hw κ stop alive T hT) (norm_four_le_two _))

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
/-- The square norm is monotone in the absolute values of the entries. -/
theorem norm_two_le {X : Type} [Fintype X] [DecidableEq C] {M N : Matrix X C ℝ}
    (h : ∀ x c, |M x c| ≤ |N x c|) : norm 2 M ≤ norm 2 N := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg 2 N) ?_
  rw [norm_two_sq, norm_two_sq]
  exact sum_le_sum fun x _ => sum_le_sum fun c _ => sq_le_sq.mpr (h x c)

omit [DecidableEq V] in
/-- The change of a kernel within the phases, for phases of at most `N` steps: the square sum of the
increments and the weight of a phase pay for it. -/
theorem change_le (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ)
    (hs : ∀ x u, start x u ≤ (step (x,u)).val) {N : ℕ}
    (hN : ∀ x u, (step (x,u)).val < start x u + N) {w : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ∀ k, w k ^ 2 ≤ l / m) (κ : ℕ → Matrix (V × Z) C ℝ) (stop : C → ℕ)
    (alive : Fin K × Z → Prop) [DecidablePred alive] {τ : ℕ} (hτ : ∀ p, alive p → p.1.val ≤ τ) :
    norm 2 (rowsAt step w κ stop alive - rowsStart step start w κ stop alive) ^ 2 ≤
      l / m * (N^2 * ∑ j ∈ range τ, ∑ q, ∑ c, (κ (j+1) q c - κ j q c)^2) := by
  classical
  have hlm : 0 ≤ l / m := div_nonneg hl (Nat.cast_nonneg m)
  have h1 (x : V) (u : Fin m) (z : Z) (c : C) :
      (rowsAt step w κ stop alive - rowsStart step start w κ stop alive) (step (x,u),z) c ^ 2 ≤
        l / m * (N * ∑ j ∈ range τ, if start x u ≤ j ∧ j < (step (x,u)).val then
          (κ (j+1) (x,z) c - κ j (x,z) c)^2 else 0) := by
    have h0 : 0 ≤ ∑ j ∈ range τ, if start x u ≤ j ∧ j < (step (x,u)).val then
        (κ (j+1) (x,z) c - κ j (x,z) c)^2 else 0 := sum_nonneg fun j _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    rw [Matrix.sub_apply]
    simp only [rowsStart, rowsAt, of_apply, Fin.isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]
    split_ifs with h2
    · rw [← mul_sub, mul_pow]
      refine mul_le_mul (hw _) ?_ (sq_nonneg _) hlm
      have h3 := hs x u
      have h4 : κ (step (x,u)).val (x,z) c - κ (start x u) (x,z) c =
          ∑ j ∈ Ico (start x u) (step (x,u)).val, (κ (j+1) (x,z) c - κ j (x,z) c) :=
        (sum_Ico_sub (fun j => κ j (x,z) c) h3).symm
      rw [h4]
      have h5 := sum_mul_sq_le_sq_mul_sq (Ico (start x u) (step (x,u)).val) (fun _ => (1:ℝ))
        fun j => κ (j+1) (x,z) c - κ j (x,z) c
      simp only [one_mul, one_pow, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h5
      refine h5.trans (mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      · have := hN x u
        exact Nat.cast_le.mpr (by omega)
      · rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => sq_nonneg _
        have h6 := mem_Ico.mp hj
        have h7 := hτ _ h2.2
        exact mem_filter.mpr ⟨mem_range.mpr (h6.2.trans_le h7), h6⟩
    · rw [sub_self, zero_pow two_ne_zero]
      exact mul_nonneg hlm (mul_nonneg (Nat.cast_nonneg _) h0)
  have h2 (x : V) (j : ℕ) : #{u : Fin m | start x u ≤ j ∧ j < (step (x,u)).val} ≤ N := by
    have h3 := card_le_card_of_injOn (fun u : Fin m => (step (x,u)).val)
      (s := ({u : Fin m | start x u ≤ j ∧ j < (step (x,u)).val} : Finset _)) (t := Ioo j (j+N))
      (fun u hu => by
        have h4 := (mem_filter.mp hu).2
        have h5 := hN x u
        exact mem_coe.mpr (mem_Ioo.mpr ⟨h4.2, (show (step (x,u)).val < j + N by omega)⟩))
      (fun u _ u' _ h => congrArg Prod.snd (step.injective (Fin.ext h)))
    refine h3.trans ?_
    rw [Nat.card_Ioo]
    omega
  rw [norm_two_sq, Fintype.sum_prod_type, ← Equiv.sum_comp step, Fintype.sum_prod_type]
  calc _ ≤ ∑ x, ∑ u, ∑ z, ∑ c, l / m * (N * ∑ j ∈ range τ,
        if start x u ≤ j ∧ j < (step (x,u)).val then (κ (j+1) (x,z) c - κ j (x,z) c)^2 else 0) :=
        sum_le_sum fun x _ => sum_le_sum fun u _ => sum_le_sum fun z _ => sum_le_sum fun c _ =>
          h1 x u z c
    _ = l / m * (N * ∑ j ∈ range τ, ∑ x, ∑ z, ∑ c, ∑ u : Fin m,
        if start x u ≤ j ∧ j < (step (x,u)).val then (κ (j+1) (x,z) c - κ j (x,z) c)^2 else 0) := by
        simp only [mul_sum]
        rw [sum_comm (s := range τ)]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm (s := range τ), sum_comm (s := (univ : Finset (Fin m)))]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_comm (s := range τ), sum_comm (s := (univ : Finset (Fin m)))]
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm]
    _ ≤ l / m * (N * ∑ j ∈ range τ, ∑ x, ∑ z, ∑ c, N * (κ (j+1) (x,z) c - κ j (x,z) c)^2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
          sum_le_sum fun x _ => sum_le_sum fun z _ => sum_le_sum fun c _ => ?_)
            (Nat.cast_nonneg _)) hlm
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h2 x j)) (sq_nonneg _)
    _ = _ := by
        simp only [← mul_sum, Fintype.sum_prod_type]
        ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
