module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Excess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sign

/-! Restore a wall against finite magnetic records, first for a bounded
inner reading. Both the choice of coefficients and the underlying
temperature may vary along the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Collision Filter MeasureTheory
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A finite exterior table approximates a bounded observation `Y`
against the clipped inner wall `X`. Each individual record has a
magnetic matrix element against the untruncated insertion. -/
def Record (π : ℕ → State) (X Y : ℕ → Observable) (x : V) : Prop :=
  ∀ t > (0 : ℝ), ∀ ε > (0 : ℝ),
    ∃ (N : ℕ) (F : Fin N → ℕ → Observable) (a : ℕ → Fin N → ℝ),
      (∀ i n, |a i n| ≤ 1) ∧
      (∀ i σ, |(∑ n, a i n • F n i : Observable) σ| ≤ 1) ∧
      (∀ n, ∃ f : V →L[ℝ] ℝ, Tendsto (fun i => pairing (π i) (X i) (F n i)) atTop (𝓝 (f x))) ∧
      ∀ᶠ i in atTop, |pairing (π i) (clipped t (X i)) (Y i) -
        pairing (π i) (clipped t (X i)) (∑ n, a i n • F n i)| ≤ ε

theorem pairing_error (π : State) (X Z Y : Observable) (hY : ∀ σ, |Y σ| ≤ 1) :
    |pairing π X Y - pairing π Z Y| ≤ ∫ σ, |X σ - Z σ| ∂π.toMeasure := by
  rw [pairing, pairing, ← integral_sub (integrable_mul π X Y) (integrable_mul π Z Y)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (((integrable_mul π X Y).sub (integrable_mul π Z Y)).abs)
      ((X.continuous.sub Z.continuous).abs.integrable_of_hasCompactSupport
        (.of_compactSpace _)) ?_)
  intro σ
  change |X σ * Y σ - Z σ * Y σ| ≤ |X σ - Z σ|
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hY σ)

private theorem table_limit {N : ℕ} {π : ℕ → State} {X : ℕ → Observable}
    {F : Fin N → ℕ → Observable} {a : ℕ → Fin N → ℝ} (ha : ∀ i n, |a i n| ≤ 1)
    (hf : ∀ n, Tendsto (fun i => pairing (π i) (X i) (F n i)) atTop (𝓝 0)) :
    Tendsto (fun i => pairing (π i) (X i) (∑ n, a i n • F n i)) atTop (𝓝 0) := by
  have ht (n : Fin N) :
      Tendsto (fun i => a i n * pairing (π i) (X i) (F n i)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hf n) ε hε] with i hi
    rw [Real.dist_eq, sub_zero] at hi
    rw [Real.dist_eq, sub_zero, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha i n)).trans_lt hi
  have hu := tendsto_finsetSum Finset.univ fun n _ => ht n
  simp only [Finset.sum_const_zero] at hu
  refine hu.congr fun i => ?_
  simp only [pairing, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_left_comm (X i _) (a i _)]
  rw [integral_finsetSum _ (fun n _ => (integrable_mul (π i) (X i) (F n i)).const_mul _)]
  simp only [integral_const_mul]

/-- When the limiting magnetic vector is zero, first use a fixed
clipping height, then a finite set of records. All the record pairings
converge on one diagonal, even with varying bounded coefficients. -/
theorem Record.vanish {π : ℕ → State} {X Y : ℕ → Observable} {x : V}
    (h : Record π X Y x) (hx : x = 0) (hY : ∀ i σ, |Y i σ| ≤ 1)
    (ht : ∀ ε > (0 : ℝ), ∃ t > (0 : ℝ), ∀ᶠ i in atTop,
      (∫ σ, |X i σ - clipped t (X i) σ| ∂(π i).toMeasure) ≤ ε) :
    Tendsto (fun i => pairing (π i) (X i) (Y i)) atTop (𝓝 0) := by
  subst x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨t, htp, hc⟩ := ht _ hδ
  obtain ⟨N, F, a, ha, hb, hf, he⟩ := h _ htp _ hδ
  have hF (n : Fin N) : Tendsto (fun i => pairing (π i) (X i) (F n i)) atTop (𝓝 0) := by
    obtain ⟨f, hf'⟩ := hf n
    simpa only [map_zero] using hf'
  filter_upwards [hc, he, Metric.tendsto_nhds.mp (table_limit ha hF) _ hδ] with i hi hu hv
  have h₁ := abs_le.mp ((pairing_error (π i) _ _ _ (hY i)).trans hi)
  have h₂ := abs_le.mp ((pairing_error (π i) _ _ _ (hb i)).trans hi)
  rw [Real.dist_eq, sub_zero] at hv ⊢
  obtain ⟨hl, hr⟩ := abs_lt.mp hv
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  exact abs_lt.mpr ⟨by linarith only [hl, hu₁, h₁.1, h₂.2],
    by linarith only [hr, hu₂, h₁.2, h₂.1]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
