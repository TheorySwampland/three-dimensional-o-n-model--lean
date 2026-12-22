module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Result

/-! The moment at a fixed interior window is bounded in units of its own variance, including chains with both endpoints inside that window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

variable {D Y : Finset I} {m : ℝ}

theorem time_cost (hq : 0 ≤ q) (hm : 0 < m) (hc : ∀ x ∈ Y, q x = 1)
    (i j : I) (k : ℕ) :
    ENNReal.ofReal (see g q i j (fun r => (elapsed q Y r / m)^k)) =
      Marked.total g q i j (fun r => ENNReal.ofReal (Marked.unitTime Y m r ^ k)) := by
  have ht (r) : elapsed q Y r / m = Marked.unitTime Y m r := by rw [elapsed_eq hc]; rfl
  rw [Marked.law_total g _ i j ((Marked.measurable_unitTime _ _).pow_const _).ennreal_ofReal,
    see,ofReal_integral_eq_lintegral_ofReal
      (integrable_end g hq i j (F := fun r => (elapsed q Y r / m)^k)
        (((continuous_elapsed _ _).div_const _).pow k))
      ((Marked.law_bound g i j hq).mono fun _ h =>
        pow_nonneg (div_nonneg (elapsed_nonneg h.2 Y) hm.le) _)]
  simp only [ht]

theorem total_cost (hq : 0 ≤ q) (hm : 0 < m) (hc : ∀ x ∈ Y, q x = 1)
    (D : Finset I) (k : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, (∑ j ∈ D, Marked.total g q i j
      (fun r => ENNReal.ofReal (Marked.unitTime Y m r ^ k))) ≤
        ENNReal.ofReal (C * row g q i D)) :
    timeMoment g q D Y m k ≤ C * mag g q D := by
  rw [mag,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn (b) : 0 ≤ see g q i b (fun r => (elapsed q Y r/m)^k) :=
    integral_nonneg_of_ae ((Marked.law_bound g i b hq).mono fun _ ht =>
      pow_nonneg (div_nonneg (elapsed_nonneg ht.2 Y) hm.le) k)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (row_nonneg ..))).mp
  rw [outer,ENNReal.ofReal_sum_of_nonneg (fun b _ => hn b)]
  simp_rw [time_cost g hq hm hc]
  exact h i

open Threshold
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

theorem window_moment (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hu : ρ < 3) (l k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {D Y : Finset ↥Λ} {o i}, (0:Site) ∈ Λ →
        0 ≤ q → q ≤ 1 → Relative.Pristine ν q D →
        Relative.points D = Relative.block o (l+i) → Y ⊆ D →
        timeMoment (freeGraph betaChi_pos.le Λ) q D Y (Relative.duration ν ρ i) k ≤
          C * mag (freeGraph betaChi_pos.le Λ) q D := by
  obtain ⟨C,hC,h⟩ := Relative.powers hν hρ hu l k
  exact ⟨C,hC,fun h0 hq hq' hd hb hy =>
    total_cost _ hq (Relative.duration_pos hν ..) (fun _ hx => hd.clean _ (hy hx)) _ _
      hC.le (h h0 hq hq' hd hb (Finset.Subset.refl _) hy)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
