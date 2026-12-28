module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.OrderedPower
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Iterated integration of a magnetic majorant with one marked singular
factor. Each slot meets a fixed weight and strictly later slots, so the first
coordinate can be integrated uniformly in all the others. The marked factor
moves from an integrated slot to one of the remaining slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation MeasureTheory
open scoped ENNReal

variable {n N : ℕ} {g k s : Point 2 → ℝ≥0∞}

/-- The product of all rows, valued in the extended half-line. -/
def chain (g k : Point 2 → ℝ≥0∞) (y : Config 2 n) : ℝ≥0∞ :=
  ∏ i, (g (y i) + ∑ j ∈ Finset.univ.filter (i < ·), k (y i - y j))

/-- One marked factor, or none. -/
def marks (s : Point 2 → ℝ≥0∞) (y : Config 2 n) : ℝ≥0∞ := 1 + ∑ i, s (y i)

theorem chain_cons (g k : Point 2 → ℝ≥0∞) (z : Point 2) (y : Config 2 n) :
    chain g k (Fin.cons z y : Config 2 (n + 1)) =
      (g z + ∑ i, k (z - y i)) * chain g k y := by
  unfold chain
  rw [Fin.prod_univ_succ]
  simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.not_lt_zero, ite_true, ite_false, zero_add]

theorem marks_cons (s : Point 2 → ℝ≥0∞) (z : Point 2) (y : Config 2 n) :
    marks s (Fin.cons z y : Config 2 (n + 1)) = marks s y + s z := by
  unfold marks
  rw [Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [add_comm (s z), add_assoc]

theorem measurable_chain (hg : Measurable g) (hk : Measurable k) :
    Measurable (chain (n := n) g k) := by
  unfold chain
  fun_prop

theorem measurable_marks (hs : Measurable s) : Measurable (marks (n := n) s) := by
  unfold marks
  fun_prop

/-- Bounds for one coordinate, uniform in the positions of the others. -/
structure RowBound (g k s : Point 2 → ℝ≥0∞) (ρ : Measure (Point 2)) (M : ℝ≥0∞) : Prop where
  fixed : ∫⁻ z, g z ∂ρ ≤ M
  later : ∀ w, ∫⁻ z, k (z - w) ∂ρ ≤ M
  marked : ∫⁻ z, s z * g z ∂ρ ≤ M
  moved : ∀ w, ∫⁻ z, s z * k (z - w) ∂ρ ≤ M * (1 + s w)

theorem RowBound.row {ρ : Measure (Point 2)} {M : ℝ≥0∞} (hb : RowBound g k s ρ M)
    (hg : Measurable g) (hk : Measurable k) (hs : Measurable s) (hn : n ≤ N)
    (y : Config 2 n) :
    ∫⁻ z, (marks s y + s z) * (g z + ∑ i, k (z - y i)) ∂ρ ≤
      2 * (N + 1) * M * marks s y := by
  set A := marks s y with hA
  have hk' (i : Fin n) : Measurable fun z => k (z - y i) :=
    hk.comp (measurable_id.sub_const _)
  have he (z : Point 2) : (A + s z) * (g z + ∑ i, k (z - y i)) =
      (A * g z + ∑ i, A * k (z - y i)) + (s z * g z + ∑ i, s z * k (z - y i)) := by
    rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [he]
  have h₁ : Measurable fun z => A * g z := hg.const_mul _
  have h₂ : Measurable fun z => ∑ i, A * k (z - y i) :=
    Finset.measurable_fun_sum _ fun i _ => (hk' i).const_mul _
  have h₃ : Measurable fun z => s z * g z := hs.mul hg
  have h₅ (i : Fin n) : Measurable fun z => s z * k (z - y i) := hs.mul (hk' i)
  have h₄ : Measurable fun z => A * g z + ∑ i, A * k (z - y i) := h₁.add h₂
  rw [lintegral_add_left h₄, lintegral_add_left h₁, lintegral_add_left h₃,
    lintegral_finsetSum _ fun i _ => (hk' i).const_mul _,
    lintegral_finsetSum _ fun i _ => h₅ i, lintegral_const_mul _ hg]
  have h₆ (i : Fin n) : ∫⁻ z, A * k (z - y i) ∂ρ = A * ∫⁻ z, k (z - y i) ∂ρ :=
    lintegral_const_mul A (hk' i)
  simp only [h₆]
  have hN : (n : ℝ≥0∞) ≤ N := by exact_mod_cast hn
  have hS : ∑ i, M * (1 + s (y i)) = n * M + M * ∑ i, s (y i) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  calc
    _ ≤ (A * M + ∑ _i : Fin n, A * M) + (M + ∑ i, M * (1 + s (y i))) := by
      gcongr with i _ i _
      · exact hb.fixed
      · exact hb.later _
      · exact hb.marked
      · exact hb.moved _
    _ ≤ (A * M + n * (A * M)) + (n + 1) * (A * M) := by
      rw [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine add_le_add le_rfl ?_
      have hx : ((n : ℝ≥0∞) + 1) * (A * M) =
          (M + (n * M + M * ∑ i, s (y i))) + n * (M * ∑ i, s (y i)) := by
        rw [hA, marks]
        ring
      rw [hx]
      exact le_self_add
    _ = 2 * (n + 1) * M * A := by ring
    _ ≤ _ := by gcongr

/-- The product bound allows a different measure and a different constant in
every slot. -/
theorem chain_lintegral (hg : Measurable g) (hk : Measurable k) (hs : Measurable s)
    (hn : n ≤ N) (ρ : Fin n → Measure (Point 2)) [∀ i, IsFiniteMeasure (ρ i)]
    (M : Fin n → ℝ≥0∞) (hb : ∀ i, RowBound g k s (ρ i) (M i)) :
    ∫⁻ y, marks s y * chain g k y ∂Measure.pi ρ ≤ ∏ i, (2 * (N + 1) * M i) := by
  induction n with
  | zero => simp [marks, chain]
  | succ n ih =>
    let ρ' : Fin n → Measure (Point 2) := fun i => ρ i.succ
    have : ∀ i, IsFiniteMeasure (ρ' i) := fun i => inferInstanceAs (IsFiniteMeasure (ρ i.succ))
    have hi := ih ((Nat.le_succ _).trans hn) ρ' (fun i => M i.succ) (fun i => hb _)
    let π := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Point 2) 0).symm
    have he : MeasurePreserving π ((ρ 0).prod (Measure.pi ρ')) (Measure.pi ρ) :=
      (measurePreserving_piFinSuccAbove ρ 0).symm
    have hπ (p : Point 2 × Config 2 n) : π p = Fin.cons p.1 p.2 := by
      simp only [π, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero]
      rfl
    have hm : Measurable fun y : Config 2 (n + 1) => marks s y * chain g k y :=
      (measurable_marks hs).mul (measurable_chain hg hk)
    rw [← he.lintegral_comp hm]
    have hm' : Measurable fun p : Point 2 × Config 2 n => marks s (π p) * chain g k (π p) :=
      hm.comp π.measurable
    rw [lintegral_prod_symm' _ hm', Fin.prod_univ_succ]
    simp only [hπ, marks_cons, chain_cons, ← mul_assoc]
    calc
      _ ≤ ∫⁻ y, 2 * (N + 1) * M 0 * (marks s y * chain g k y) ∂Measure.pi ρ' := by
        refine lintegral_mono fun y => ?_
        have hk' : Measurable fun z => (marks s y + s z) * (g z + ∑ i, k (z - y i)) := by
          fun_prop
        rw [lintegral_mul_const _ hk', ← mul_assoc]
        exact mul_le_mul_left ((hb 0).row hg hk hs ((Nat.le_succ _).trans hn) y) _
      _ ≤ _ := by
        have hm₀ : Measurable fun y : Config 2 n => marks s y * chain g k y :=
          (measurable_marks hs).mul (measurable_chain hg hk)
        rw [lintegral_const_mul _ hm₀]
        exact mul_le_mul_right hi _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
