module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Adapt

/-! The joint expectation over the coins and the spins, for bounded measurable readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

open MeasureTheory LeeYang
open Record (law mean_eq_integral law_probability)

section Tame

variable {I : Type} [Fintype I] {N : ℕ+} {H F G : (I → Spin N) → ℝ}

/-- Bounded measurable readings. -/
def Tame (F : (I → Spin N) → ℝ) : Prop := Measurable F ∧ ∃ M : ℝ, ∀ σ, |F σ| ≤ M

theorem Tame.integrable (hF : Tame F) (hH : Continuous H) : Integrable F (law H) := by
  have := law_probability (N := N) hH
  obtain ⟨M, hM⟩ := hF.2
  exact Integrable.of_bound hF.1.aestronglyMeasurable M (ae_of_all _ hM)

omit [Fintype I] in
theorem Tame.add (hF : Tame F) (hG : Tame G) : Tame fun σ => F σ + G σ :=
  let ⟨M, hM⟩ := hF.2
  let ⟨M', hM'⟩ := hG.2
  ⟨hF.1.add hG.1, M + M', fun σ => (abs_add_le _ _).trans (add_le_add (hM σ) (hM' σ))⟩

omit [Fintype I] in
theorem Tame.const_mul (hF : Tame F) (t : ℝ) : Tame fun σ => t * F σ :=
  let ⟨M, hM⟩ := hF.2
  ⟨hF.1.const_mul t, |t| * M, fun σ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM σ) (abs_nonneg t)⟩

omit [Fintype I] in
theorem Tame.sq (hF : Tame F) : Tame fun σ => F σ ^ 2 :=
  let ⟨M, hM⟩ := hF.2
  ⟨hF.1.pow_const 2, M ^ 2, fun σ => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM σ) 2⟩

omit [Fintype I] in
theorem tame_const (t : ℝ) : Tame fun _ : I → Spin N => t :=
  ⟨measurable_const, |t|, fun _ => le_rfl⟩

omit [Fintype I] in
theorem tame_test {P : (I → Spin N) → Prop} [DecidablePred P] (h : MeasurableSet {σ | P σ}) :
    Tame fun σ => if P σ then (1:ℝ) else 0 :=
  ⟨Measurable.ite h measurable_const measurable_const, 1, fun σ => by dsimp only; split_ifs <;> simp⟩

theorem mean_tame_add (hH : Continuous H) (hF : Tame F) (hG : Tame G) :
    mean H (fun σ => F σ + G σ) = mean H F + mean H G := by
  simp only [mean_eq_integral]
  exact integral_add (hF.integrable hH) (hG.integrable hH)

theorem mean_tame_mono (hH : Continuous H) (hF : Tame F) (hG : Tame G) (h : ∀ σ, F σ ≤ G σ) :
    mean H F ≤ mean H G := by
  simp only [mean_eq_integral]
  exact integral_mono (hF.integrable hH) (hG.integrable hH) h

end Tame

variable {T : Type} [Fintype T] {N : ℕ+} {p : ℝ} {H : (Vertex T → Spin N) → ℝ}
  {F G : (T → Bool) → (Vertex T → Spin N) → ℝ}

theorem coin_nonneg (hp : 0 ≤ p) (h1 : p ≤ 1) (ω : T → Bool) : 0 ≤ coin p ω :=
  Finset.prod_nonneg fun x _ => by split_ifs <;> linarith

theorem sum_coin [DecidableEq T] (p : ℝ) : ∑ ω : T → Bool, coin p ω = 1 := by
  have h := Finset.prod_univ_sum (fun _ : T => (Finset.univ : Finset Bool))
    fun _ b => if b = true then p else 1 - p
  rw [Fintype.piFinset_univ] at h
  unfold coin
  rw [← h]
  simp

variable [DecidableEq T]

/-- The expectation over the coins and the spins. -/
def chance (p : ℝ) (H : (Vertex T → Spin N) → ℝ)
    (F : (T → Bool) → (Vertex T → Spin N) → ℝ) : ℝ := ∑ ω, coin p ω * mean H (F ω)

theorem chance_mono (hp : 0 ≤ p) (h1 : p ≤ 1) (hH : Continuous H) (hF : ∀ ω, Tame (F ω))
    (hG : ∀ ω, Tame (G ω)) (h : ∀ ω σ, F ω σ ≤ G ω σ) : chance p H F ≤ chance p H G :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (mean_tame_mono hH (hF ω) (hG ω) (h ω)) (coin_nonneg hp h1 ω)

theorem chance_add (hH : Continuous H) (hF : ∀ ω, Tame (F ω)) (hG : ∀ ω, Tame (G ω)) :
    chance p H (fun ω σ => F ω σ + G ω σ) = chance p H F + chance p H G := by
  simp only [chance, mean_tame_add hH (hF _) (hG _), mul_add, Finset.sum_add_distrib]

theorem chance_const_mul (t : ℝ) : chance p H (fun ω σ => t * F ω σ) = t * chance p H F := by
  simp only [chance, LayerBridge.Capacity.mean_const_mul, Finset.mul_sum, mul_left_comm]

theorem chance_const {f : (Vertex T → Spin N) → ℝ} {t : ℝ}
    (h : ∀ ω, mean H (F ω) = mean H f) (ht : mean H f = t) : chance p H F = t := by
  simp only [chance, h, ht, ← Finset.sum_mul, sum_coin, one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end
