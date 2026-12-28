module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Cell

/-! An estimate with two varying magnetic windows, at the XY scaling dimension.
Their amplitudes remain separate so that the Ward derivative can act on either
window. The Cauchy–Schwarz and subword calculations reuse OrderedPhase.Wick. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open Critical.Interaction OrderedPhase.Wick
open Function (update)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n : ℕ}

theorem WardMoments.integrable_subword_sq (hm : WardMoments μ)
    (s : Finset (Fin n)) (f : Fin n → SpinTest 2) :
    Integrable (fun ω : Field 2 => (∏ i ∈ s, ω (f i))^2) μ.toMeasure := by
  let g := (subword s f).test
  simp_rw [← subword_read, Word.read]
  simpa only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, ← sq] using
    hm _ (Fin.append g g)

/-- The bound allows any square-integrable external magnetic observable. -/
theorem WardMoments.local_pair (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hc : ConformalLaw μ Δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : Field 2 → ℝ), Integrable (fun ω => (H ω)^2) μ.toMeasure →
      ∀ (d M L : ℝ), 0 < d → 0 ≤ M → 0 ≤ L → ∀ (x : Point 2) (f g : SpinTest 2),
      (∀ y, ‖f y‖ ≤ M) → (∀ y, ‖g y‖ ≤ L) →
      tsupport ⇑f ⊆ Metric.closedBall x (4*d) → tsupport ⇑g ⊆ Metric.closedBall x (4*d) →
      |∫ ω, ω f * ω g * H ω ∂μ.toMeasure| ≤
        D * d^(6-2*Δ) * M * L * Real.sqrt (∫ ω, (H ω)^2 ∂μ.toMeasure) := by
  obtain ⟨C, hC, hbound⟩ := hm.local_power hk hc (2*2)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro H hH d M L hd hM hL x f g hf hg hsf hsg
  have hp : (d^(3-Δ))^2 = d^(6-2*Δ) := by
    rw [sq, ← Real.rpow_add hd, show 3 - Δ + (3 - Δ) = 6 - 2 * Δ by ring]
  have hs₂ (u : SpinTest 2) : Integrable (fun ω : Field 2 => ((ω u)^2)^2) μ.toMeasure := by
    simpa only [Fin.prod_const, ← pow_mul] using hm (2*2) (fun _ => u)
  have hb (u : SpinTest 2) {A : ℝ} (hA : 0 ≤ A) (hu : ∀ y, ‖u y‖ ≤ A)
      (hs : tsupport ⇑u ⊆ Metric.closedBall x (4*d)) :
      Real.sqrt (∫ ω, ((ω u)^2)^2 ∂μ.toMeasure) ≤ Real.sqrt C * (d^(6-2*Δ) * A^2) := by
    have hu' := (le_abs_self _).trans (hbound x d A hd hA u hu hs)
    simp only [pow_mul] at hu'
    exact (Real.sqrt_le_sqrt hu').trans_eq
      (by rw [Real.sqrt_mul hC.le, Real.sqrt_sq (sq_nonneg _), mul_pow, hp])
  have hfg : Integrable (fun ω : Field 2 => (ω f * ω g)^2) μ.toMeasure := by
    simpa [Fin.prod_univ_succ, sq, mul_assoc] using hm 4 ![f,g,f,g]
  have hp' : (∫ ω, (ω f * ω g)^2 ∂μ.toMeasure) ≤ C * (d^(6-2*Δ) * M * L)^2 := by
    simp only [mul_pow]
    refine (le_abs_self _).trans ((abs_integral_mul_le_sqrt (hs₂ f) (hs₂ g)).trans ?_)
    refine (mul_le_mul (hb f hM hf hsf) (hb g hL hg hsg) (Real.sqrt_nonneg _)
      (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt hC.le]
    ring
  refine (abs_integral_mul_le_sqrt hfg hH).trans (mul_le_mul_of_nonneg_right ?_
    (Real.sqrt_nonneg _))
  refine (Real.sqrt_le_sqrt hp').trans_eq ?_
  rw [Real.sqrt_mul hC.le, Real.sqrt_sq (by positivity)]
  ring

/-- Keeping all remaining tests fixed gives one constant for the two variable slots. -/
theorem WardMoments.cell_pair (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hc : ConformalLaw μ Δ) (f : Fin n → SpinTest 2) {i j : Fin n} (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d M L : ℝ), 0 < d → 0 ≤ M → 0 ≤ L →
      ∀ (x : Point 2) (u v : SpinTest 2), (∀ y, ‖u y‖ ≤ M) → (∀ y, ‖v y‖ ≤ L) →
      tsupport ⇑u ⊆ Metric.closedBall x (4*d) → tsupport ⇑v ⊆ Metric.closedBall x (4*d) →
      |mixedMoment μ (update (update f i u) j v)| ≤ C * d^(6-2*Δ) * M * L := by
  let s := (Finset.univ.erase i).erase j
  let H (ω : Field 2) := ∏ k ∈ s, ω (f k)
  have hH : Integrable (fun ω => (H ω)^2) μ.toMeasure := hm.integrable_subword_sq s f
  obtain ⟨D, hD, ht⟩ := hm.local_pair hk hc
  let B := Real.sqrt (∫ ω, (H ω)^2 ∂μ.toMeasure)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨D * B + 1, by positivity, fun d M L hd hM hL x u v hu hv hu' hv' => ?_⟩
  rw [← blockMoment_univ,
    blockMoment_update_pair (Finset.mem_univ _) (Finset.mem_univ _) hij]
  refine (ht H hH d M L hd hM hL x u v hu hv hu' hv').trans ?_
  change D * d^(6-2*Δ) * M * L * B ≤ _
  rw [add_mul, add_mul, add_mul]
  exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

/-- The same estimate with just one varying slot. -/
theorem WardMoments.local_single (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hc : ConformalLaw μ Δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : Field 2 → ℝ), Integrable (fun ω => (H ω)^2) μ.toMeasure →
      ∀ (d M : ℝ), 0 < d → 0 ≤ M → ∀ (x : Point 2) (f : SpinTest 2),
      (∀ y, ‖f y‖ ≤ M) → tsupport ⇑f ⊆ Metric.closedBall x (4*d) →
      |∫ ω, ω f * H ω ∂μ.toMeasure| ≤
        D * d^(3-Δ) * M * Real.sqrt (∫ ω, (H ω)^2 ∂μ.toMeasure) := by
  obtain ⟨C, hC, hbound⟩ := hm.local_power hk hc 2
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun H hH d M hd hM x f hf hs => ?_⟩
  have hi : Integrable (fun ω : Field 2 => (ω f)^2) μ.toMeasure := by
    simpa only [Fin.prod_const] using hm 2 (fun _ => f)
  refine (abs_integral_mul_le_sqrt hi hH).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  refine (Real.sqrt_le_sqrt ((le_abs_self _).trans (hbound x d M hd hM f hf hs))).trans_eq ?_
  rw [Real.sqrt_mul hC.le, Real.sqrt_sq (by positivity), mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
