module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Toll

/-! The conditional cost in one record controls all low Appell means, with the
quarter power of the full marked width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Deficit.Subspace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R k r n K l b : ℕ} {A B u v s w : ℝ} {p t : ℤ} {D : Finset Site}
  {P : Protocol ↥D K} {ξ : Record K} {G : Record K → SpinConfiguration N → ℝ}

/-- The conditional cost, before a fixed factor for enlarging an interval. -/
def budget (P : Protocol ↥D K) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : ℝ) (R r n : ℕ) (p : ℤ) (l : ℕ) (ξ : Record K) : ℝ :=
  (after P (signal i j D) ν.toMeasure l ξ
    (toll i j ν p n R (ahead D A R r p))) ^ (1/((2*n:ℕ):ℝ))

theorem after_toll (hq : Regular (signal i j D) ν.toMeasure) :
    1 ≤ after P (signal i j D) ν.toMeasure l ξ (toll i j ν p n R (ahead D A R r p)) := by
  refine le_trans (P.cond_const (k := l) (ξ := ξ) hq 1).symm.le ?_
  exact P.cond_mono hq (fun _ => integrable_const _) (fun _ => toll_tame.integrable)
    fun _ _ => toll_one _

theorem budget_one (hq : Regular (signal i j D) ν.toMeasure) :
    1 ≤ budget P i j ν A R r n p l ξ :=
  Real.one_le_rpow (after_toll hq) (by positivity)

theorem budget_power (hq : Regular (signal i j D) ν.toMeasure) (hn : 1 ≤ n) :
    budget P i j ν A R r n p l ξ ^ (2*n) =
      after P (signal i j D) ν.toMeasure l ξ (toll i j ν p n R (ahead D A R r p)) := by
  rw [budget,← Real.rpow_mul_natCast (zero_le_one.trans (after_toll hq)),
    one_div_mul_cancel (by positivity : ((2*n:ℕ):ℝ) ≠ 0),Real.rpow_one]

theorem budget_cell (h : Screened P (signal i j D) (past N p) b G) (hl : l ≤ b)
    (hn : 1 ≤ n) (m : Fin 6) (z : Cap.Index R) :
    rect (firstBand (ahead D A R r p) (m.val+1) (Cap.Index.left z) (Cap.Index.width z) R)
      (fun x => after P (signal i j D) ν.toMeasure l ξ (appellAt i j ν R x)) ≤
      budget P i j ν A R r n p l ξ * Cap.Index.width z ^ (1/4:ℝ) := by
  let S := firstBand (ahead D A R r p) (m.val+1) (Cap.Index.left z) (Cap.Index.width z) R
  have hq := h.signal.regular ν.toMeasure
  have hz := Cap.Index.pos z
  have hc : 1 ≤ budget P i j ν A R r n p l ξ := budget_one hq
  refine le_of_pow_le_pow_left₀ (by omega : 2*n ≠ 0) (by positivity) ?_
  rw [mul_pow,budget_power hq hn]
  have h₁ := after_expense (ν := ν) (ξ := ξ) h hl (Fintype.piFinset S)
    (appellAt i j ν R) (fun x => tame_appell x) n
  refine h₁.trans ?_
  have h₂ := P.cond_mono (k := l) (ξ := ξ) (Φ := fun _ =>
    fee i j ν p n (ahead D A R r p) (m.val+1) z)
    (Ψ := fun _ => toll i j ν p n R (ahead D A R r p)) hq
    (fun _ => (fee_tame z).integrable) (fun _ => toll_tame.integrable)
    fun _ => fee_le m z
  unfold fee at h₂
  rw [P.cond_smul,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)] at h₂
  exact h₂

theorem quarter_cover (hu : 0 < u) (hv : 0 < v) (h : v ≤ 4*u) :
    v^(1/4:ℝ) ≤ 2*u^(1/4:ℝ) := by
  refine (Real.rpow_le_rpow hv.le h (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  rw [Real.mul_rpow (by norm_num) hu.le]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
    (by norm_num : (1:ℝ)/4 ≤ 1/2)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  norm_num

/-- Uniform bound for the nonempty Appell means up to order six. -/
def LowBound (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (D : Finset Site) (E : (SpinConfiguration N → ℝ) → ℝ) (C : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J ≤ 6 →
    ∀ X : J → Finset Site, (∀ a, X a ⊆ D) → ∀ (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 →
      ∀ a : J, (∀ x ∈ X a, x 0 ∈ levels t u R) →
        rect X (fun x => E (Tensor.appell (state ν.toMeasure) (signalAt i j ν R) x)) ≤
          C*u^(1/4:ℝ)

theorem low_budget {P : Protocol ↥(slab s w R) K}
    (h : Screened P (signal i j _) (past N p) b G)
    (hl : l ≤ b) (hn : 1 ≤ n) (hR : 1 ≤ R) :
    LowBound i j ν R (ahead (slab s w R) A R r p)
      (after P (signal i j _) ν.toMeasure l ξ) (2*budget P i j ν A R r n p l ξ) := by
  intro J _ _ hJ X hs t u hu hu' a hi
  have hj : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨a⟩
  let m : Fin 6 := ⟨Fintype.card J-1,by omega⟩
  obtain ⟨z,hz,h₁⟩ := cover_first (i := i) (j := j) (ν := ν) hR hu hu' a X hs hi
    (show m.val+1 = Fintype.card J from Nat.sub_add_cancel hj)
  refine (h₁ _).trans ((budget_cell h hl hn m z).trans ?_)
  have hR₀ : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hc : 1 ≤ budget P i j ν A R r n p l ξ := budget_one (h.signal.regular _)
  have h₂ := quarter_cover ((by positivity : (0:ℝ) < 1/R).trans_le hu) (Cap.Index.pos z) hz
  exact (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hc)).trans_eq (by ring)


theorem Price.mean_budget (h : Price i j ν A R r (2*n) p D B)
    (hq : Regular (signal i j D) ν.toMeasure) (hn : 6 ≤ n) (hr : 216 ≤ r) (hB : 0 ≤ B) :
    P.mean (signal i j D) ν.toMeasure (fun ξ => budget P i j ν A R r n p l ξ ^ (2*n)) ≤
      ((r:ℝ)^(6*B+2))^(2*n) := by
  simp_rw [budget_power hq (by omega : 1 ≤ n)]
  unfold after
  rw [Screen.mean_cond hq toll_tame.integrable]
  exact h.toll hn hr hB

theorem Price.outside_budget (h : Price i j ν A R r (2*n) p D B)
    (hq : Regular (signal i j D) ν.toMeasure) (hn : 6 ≤ n) (hr : 216 ≤ r)
    (hB : 0 ≤ B) (M : ℝ) :
    Outside P (signal i j D) ν.toMeasure ((r:ℝ)^(-M)) (fun ξ => ∀ l ≤ K,
      budget P i j ν A R r n p l ξ ≤ (r:ℝ)^(6*B+2+max M 0)) := by
  let E := 6*B+2+max M 0
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr₀ := zero_lt_one.trans_le hr₁
  have hm : ((r:ℝ)^(6*B+2))^(2*n) ≤ ((r:ℝ)^E)^(2*n) * (r:ℝ)^(-M) := by
    rw [← Real.rpow_mul_natCast hr₀.le,← Real.rpow_mul_natCast hr₀.le,← Real.rpow_add hr₀]
    refine Real.rpow_le_rpow_of_exponent_le hr₁ ?_
    have h₂ : (1:ℝ) ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*n)
    unfold E
    nlinarith [le_max_left M 0,le_max_right M 0]
  refine (Outside.maximal P hq (v := ((r:ℝ)^E)^(2*n)) (G := Terminal.toll i j ν p n R (ahead D A R r p))
    (fun σ => zero_le_one.trans (toll_one σ)) toll_tame.integrable
    (by positivity) ((h.toll hn hr hB).trans hm)).imp ?_
  intro ξ hξ l hl
  exact le_of_pow_le_pow_left₀ (by omega : 2*n ≠ 0) (by positivity)
    ((budget_power hq (by omega)).trans_le (hξ l hl))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
