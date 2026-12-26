module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Effective

/-! Entropy paid by all older groups of binary probes, in addition to the physical
record. The comparison uses the same terminal posterior as the physical bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Information Scan PhaseDiagram
open Moderate.Record (continuous_dyadicAction readings)
open Moderate.Variance (Tame)

variable {N : ℕ+} {a b : Fin N} {T κ ι : Type} [Fintype T] [DecidableEq T]
  [Fintype κ] [Fintype ι] {R : ℕ} {H : Config T N → ℝ} (hab : a ≠ b) (hH : Continuous H)
  {P : Plan T R} (j : Fin R) {D : Channel (T → Spin N) κ} (B : Channel (T → Spin N) ι)
  {M : Expectation (T → Spin N)} {A : Set (Spin N → ℝ)} {L : ℝ}

def singleGroup {F : Spin N → ℝ} {l : ℝ} (M : Expectation (T → Spin N))
    (hF : F ∈ A) (hc : Continuous F) (ha : ∀ t, |l * F t| ≤ 1 / 2) :
    Budget M A (group M (continuous_signal hc) (fun _ _ => ha _)) where
  index := Unit
  test _ := F
  member _ := hF
  fee _ := l ^ 2
  nonneg _ := sq_nonneg _
  entropy ι _ B E := by
    rw [Fintype.sum_unique, ← mul_assoc]
    exact group_entropy M E (continuous_signal hc) (fun _ _ => ha _) B

theorem strength_single {F : Spin N → ℝ} {l : ℝ} (M : Expectation (T → Spin N))
    (hF : F ∈ A) (hc : Continuous F) (ha : ∀ t, |l * F t| ≤ 1 / 2) :
    (singleGroup M hF hc ha).strength = l ^ 2 := by
  change ∑ _ : Unit, l ^ 2 = _
  rw [Fintype.sum_unique]

theorem info_tensor (hp : Coins P) (q : Budget M A D) (ht : ∀ F ∈ A, Continuous F)
    (hb : ∀ F ∈ A, full hab hH P j (D.tensor B) (deviation M F) ≤ L) :
    info hab hH P j (D.tensor B) ≤ info hab hH P j B + 2 * (q.strength * L) := by
  let f (i : q.index) := deviation M (q.test i)
  have hf (i : q.index) (x : T) : Continuous (f i x) :=
    deviation_continuous M (ht _ (q.member i)) x
  let g (i : q.index) : Total T R N := fun ω σ =>
    ∑ x, (D.tensor B).gain (terminal hab hH P j ω σ) (f i x)
  have hg (i : q.index) (ω : Tape T R) : Tame (g i ω) :=
    tame_sum Finset.univ fun x => terminal_gain_tame hab hH P j _ (hf i x) ω
  let p (i : q.index) : Total T R N := fun ω σ => q.fee i * g i ω σ
  have ht' (i : q.index) (ω : Tape T R) : Tame (p i ω) := (hg i ω).const_mul _
  have hp' (ω : Tape T R) : Tame (fun σ => ∑ i, p i ω σ) :=
    tame_sum _ fun i => ht' i ω
  have h₁ := hp.scaled_mono hH (terminal_entropy_tame hab hH P j (D.tensor B))
    (fun ω => (terminal_entropy_tame hab hH P j B ω).add ((hp' ω).const_mul 2))
    (fun ω σ => q.entropy _ B (terminal hab hH P j ω σ))
  refine h₁.trans ?_
  rw [scaled_add P hH (terminal_entropy_tame hab hH P j B)
      (fun ω => (hp' ω).const_mul 2), scaled_mul, scaled_sum P hH Finset.univ ht',
    Budget.strength, Finset.sum_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
    (by norm_num))
  change scaled H P (fun ω σ => q.fee i * g i ω σ) ≤ _
  rw [scaled_mul]
  have he : scaled H P (g i) = full hab hH P j (D.tensor B) (f i) :=
    full_eq hab hH P j _ (hf i)
  rw [he]
  exact mul_le_mul_of_nonneg_left (hb _ (q.member i)) (q.nonneg i)

variable {k : ℕ} {hab : a ≠ b} {β s h v C K l : ℝ} {P : Plan (DyadicTorus k) R}
  {j : Fin R} {D : Channel (DyadicTorus k → Spin N) κ}

theorem Model.combined (m : Model hab β s h P j v C) (hl : Level hab β s h P j v K)
    (q : Budget (priorLaw β a b k s h) (readings hab) D)
    {F : Spin N → ℝ} (hF : F ∈ readings hab) (ha : ∀ t, |l * F t| ≤ 1 / 2) :
    let M := priorLaw β a b k s h
    let B := group M (continuous_signal (m.regular.continuous F hF)) (fun _ _ => ha _)
    info hab (continuous_dyadicAction β a b k s h) P j (D.tensor (B.rebase M)) ≤
      (physicalCost + 2) * (v + q.strength) * K * Real.sqrt (v + q.strength + l ^ 2) := by
  intro M B
  have hH := continuous_dyadicAction β a b k s h
  have hc := m.regular.continuous F hF
  have hint (f : Spin N → ℝ) (hf : f ∈ readings hab) :
      full hab hH P j (D.tensor (B.rebase M)) (deviation M f) ≤
        K * Real.sqrt (v + q.strength + l ^ 2) := by
    have h₁ := hl.full_bound (q.append hF hc ha) hf
    rw [Budget.strength_append, ← add_assoc] at h₁
    exact h₁
  have h₁ := info_tensor hab hH j (B.rebase M) m.coins q m.regular.continuous hint
  have h₂ := m.effective hl (singleGroup M hF hc ha)
  rw [strength_single] at h₂
  refine h₁.trans (le_trans (add_le_add h₂ le_rfl) ?_)
  have hp := physicalCost_pos
  have hq := q.strength_nonneg
  have hk := hl.pos
  have hv := m.pos
  have hs : Real.sqrt (v + l ^ 2) ≤ Real.sqrt (v + q.strength + l ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ physicalCost * K * v)
  have h₄ : 0 ≤ (physicalCost * q.strength + 2 * v) * K * Real.sqrt (v + q.strength + l ^ 2) :=
    by positivity
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
