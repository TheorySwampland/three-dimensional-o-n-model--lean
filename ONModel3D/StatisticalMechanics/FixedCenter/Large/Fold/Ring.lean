module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Grid
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Path

/-! Reflection inequalities for a ring of layers, continuity/fold-spectrum.md,
section 1, for cuts through sites. The steps of the ring are arbitrary
continuous kernels on a compact space of layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory Matrix

variable {X : Type*}

/-- The product of the steps along a cyclic path. -/
def cycle (M : ℕ) [NeZero M] (A : ℕ → X → X → ℂ) (σ : Fin M → X) : ℂ :=
  ∏ k : Fin M, A k (σ k) (σ (k + 1))

/-- The integral over all cyclic paths. -/
def loop [MeasurableSpace X] (μ : Measure X) (M : ℕ) [NeZero M] (A : ℕ → X → X → ℂ) : ℂ :=
  ∫ σ, cycle M A σ ∂Measure.pi fun _ : Fin M => μ

variable [PseudoMetricSpace X]

theorem continuous_cycle (M : ℕ) [NeZero M] {A : ℕ → X → X → ℂ}
    (hA : ∀ k, Continuous (fun z : X × X => A k z.1 z.2)) : Continuous (cycle M A) :=
  continuous_finsetProd _ fun k _ => (hA k).comp (g := fun z : X × X => A k z.1 z.2)
    (f := fun σ : Fin M → X => (σ k, σ (k + 1)))
    ((continuous_apply k).prodMk (continuous_apply (k + 1)))

theorem continuous_fold {A : ℕ → X → X → ℂ}
    (hA : ∀ k, Continuous (fun z : X × X => A k z.1 z.2)) (L c k : ℕ) :
    Continuous (fun z : X × X => fold A L c k z.1 z.2) := by
  unfold fold
  split_ifs
  · exact hA _
  · exact continuous_star.comp ((hA _).comp continuous_swap)

omit [PseudoMetricSpace X] in
/-- A weighted sum over sample points is a trace. -/
theorem sum_cycle {M n : ℕ} [NeZero M] {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j) (p : Fin n → X)
    (A : ℕ → X → X → ℂ) :
    (∑ τ : Fin M → Fin n, ((∏ r, w (τ r) : ℝ) : ℂ) * cycle M A (p ∘ τ)) =
      trace (List.ofFn fun k : Fin M => (Matrix.of fun i j =>
        ((√(w i) : ℝ) : ℂ) * A k (p i) (p j) * ((√(w j) : ℝ) : ℂ) : Matrix _ _ ℂ)).prod := by
  rw [trace_ofFn]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Matrix.of_apply, Finset.prod_mul_distrib, cycle, Function.comp_apply]
  have h : (∏ k : Fin M, ((√(w (τ (k + 1))) : ℝ) : ℂ)) = ∏ k : Fin M, ((√(w (τ k)) : ℝ) : ℂ) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin M)) fun k => ((√(w (τ k)) : ℝ) : ℂ)
  rw [h, mul_right_comm, ← Finset.prod_mul_distrib]
  congr 1
  push_cast
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw _)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsProbabilityMeasure μ]

/-- An inequality between a trace and one of finitely many traces passes from
weighted sums to integrals. -/
theorem exists_le_of_grid {M s : ℕ} [NeZero M] {A : ℕ → X → X → ℂ} {F : ℕ → ℕ → X → X → ℂ}
    (hA : ∀ k, Continuous (fun z : X × X => A k z.1 z.2))
    (hF : ∀ c k, Continuous (fun z : X × X => F c k z.1 z.2))
    (h : ∀ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → X), (∀ j, 0 ≤ w j) → ∃ c < s,
      ‖∑ τ : Fin M → Fin n, ((∏ r, w (τ r) : ℝ) : ℂ) * cycle M A (p ∘ τ)‖ ≤
        (∑ τ : Fin M → Fin n, ((∏ r, w (τ r) : ℝ) : ℂ) * cycle M (F c) (p ∘ τ)).re) :
    ∃ c < s, ‖loop μ M A‖ ≤ (loop μ M (F c)).re := by
  by_contra! hn
  have hs : 0 < s := by
    obtain ⟨c, hc, -⟩ := h 0 Fin.elim0 Fin.elim0 (fun j => j.elim0)
    omega
  have : NeZero s := ⟨hs.ne'⟩
  obtain ⟨c₀, hc₀⟩ := Finite.exists_min fun c : Fin s => ‖loop μ M A‖ - (loop μ M (F c)).re
  let ε := (‖loop μ M A‖ - (loop μ M (F c₀)).re) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr (hn c₀ c₀.2)) three_pos
  obtain ⟨n, w, p, hw, hg⟩ := exists_grid (R := Fin M) (ι := Option (Fin s)) μ
    (fun i => i.elim (cycle M A) fun c => cycle M (F c))
    (fun i => by cases i with
      | none => exact continuous_cycle M hA
      | some c => exact continuous_cycle M (hF c)) hε
  obtain ⟨c, hc, hle⟩ := h n w p hw
  have h1 := hg none
  have h2 := hg (some ⟨c, hc⟩)
  have h3 := hc₀ ⟨c, hc⟩
  simp only [Option.elim_none, Option.elim_some] at h1 h2
  have h4 := (norm_sub_norm_le _ _).trans h1
  have h5 := (Complex.abs_re_le_norm _).trans ((norm_sub_rev _ _).trans_le h2)
  rw [Complex.sub_re] at h5
  have h6 := (abs_le.mp h5).2
  change ‖loop μ M A‖ - _ ≤ ε at h4
  change _ - (loop μ M (F c)).re ≤ ε at h6
  have h7 : 3 * ε ≤ ‖loop μ M A‖ - (loop μ M (F c)).re := by
    unfold ε
    linarith only [h3]
  linarith only [h4, h6, h7, hle, hε]

/-- A ring of an even number of cells is dominated by one completely folded ring. -/
theorem norm_loop_le {m L : ℕ} (hm : 0 < m) [NeZero (2 * m * L)] {A : ℕ → X → X → ℂ}
    (hA : ∀ k, Continuous (fun z : X × X => A k z.1 z.2)) :
    ∃ c < 2 * m, ‖loop μ (2 * m * L) A‖ ≤ (loop μ (2 * m * L) (fold A L c)).re := by
  refine exists_le_of_grid μ hA (fun c k => continuous_fold hA L c k) fun n w p hw => ?_
  let B (k : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    ((√(w i) : ℝ) : ℂ) * A k (p i) (p j) * ((√(w j) : ℝ) : ℂ)
  obtain ⟨c, hc, h⟩ := trace_fold (L := L) hm B
  refine ⟨c, hc, ?_⟩
  rw [sum_cycle hw, sum_cycle hw]
  refine h.trans_eq (congrArg (fun Y : Matrix _ _ ℂ => (trace Y).re) ?_)
  refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
  ext i j
  simp only [fold, B, Matrix.of_apply]
  split_ifs
  · rfl
  · simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
