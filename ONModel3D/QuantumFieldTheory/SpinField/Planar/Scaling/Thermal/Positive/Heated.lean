module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Compactness
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Extraction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Moment

/-! Compactness of the heated field in the original critical probe unit.
The row laws may vary with the spacing. First use each row's own box
susceptibility, then compare it to the critical box susceptibility.
This step allows a zero limiting multiplier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {ρ : ℕ → ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}

/-- The second and higher even moment bounds in box units have constants
independent of the spin law. This gives a joint limit for moving laws. -/
theorem box_subseq (hS : IsRawField S) (hi : ∀ j, Mesh.Input (ρ j)) (a : ℕ → Spacing) :
    ∃ (k : ℕ → ℕ) (P : FieldLaw 2), StrictMono k ∧ HasFieldLimit atTop
      (fun i => law (ρ (k i)) S (varianceUnit _ (hi (k i)).positive.twoPoint_nonneg) (a (k i))) P := by
  let z (j : ℕ) := varianceUnit _ (hi j).positive.twoPoint_nonneg
  let F (j : ℕ) (b : Spacing) (σ : SpinConfiguration 2) := (z j b).val • S b σ
  have hF (j : ℕ) : IsLatticeField (z j) (F j) := lattice_scaled hS (z j)
  let laws (j : ℕ) := (ρ j).map (F j (a j))
  have hw : ∃ (k : ℕ → ℕ) (P : FieldLaw 2), StrictMono k ∧
      Tendsto (laws ∘ k) atTop (𝓝 P) := by
    refine exists_weak_subseq laws fun i =>
      ⟨testSize, envelopeConstant ^ 2, continuous_testSize, sq_nonneg _, fun j f => ⟨?_, ?_⟩⟩
    · exact (hF j).integrable _ _ ((continuous_eval_const (componentTest i f)).pow 2)
    · dsimp only [laws]
      rw [(hF j).power_integral, ← mul_pow]
      exact integral_component_sq_le (hi j).reflected.stationary (hF j) _ i f
  obtain ⟨k, P, hk, ht⟩ := hw
  refine ⟨k, P, hk, hasFieldLimit_of_even_moments ht fun i n f => ?_⟩
  refine ⟨2 * (4 * Real.exp 1 * n) ^ n * (envelopeConstant * testSize f) ^ (2*n),
    fun j => ⟨(hF (k j)).integrable _ _ ((continuous_eval_const (componentTest i f)).pow _), ?_⟩⟩
  exact ((hF (k j)).power_integral (ρ (k j)) (a (k j)) (componentTest i f) (2*n)).trans_le
    ((hi (k j)).pressure.even_le (hi (k j)).reflected.stationary (hF (k j)) _ i f n)

/-- Smaller two-point functions increase the box unit. -/
theorem varianceUnit_anti {μ : ProbabilityMeasure (SpinConfiguration 2)}
    (hμ : Mesh.Input μ) (hν : Mesh.Input ν) (h : ∀ x, spinTwoPoint μ x ≤ spinTwoPoint ν x)
    (a : Spacing) :
    (varianceUnit ν hν.positive.twoPoint_nonneg a).val ≤
      (varianceUnit μ hμ.positive.twoPoint_nonneg a).val := by
  have hχ : susceptibility μ (meshRadius a) ≤ susceptibility ν (meshRadius a) :=
    Finset.sum_le_sum fun x _ => h x
  apply div_le_div_of_nonneg_right _ (pow_pos a.property 3).le
  exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (pow_pos (Nat.cast_pos.mpr (meshRadius_pos a)) 3)
    (susceptibility_pos hμ.positive.twoPoint_nonneg _)))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hχ (by positivity)))

/-- In the original probe normalization the multiplier of the moving
box field is bounded above. Compactness permits it to tend to zero. -/
theorem dominated_subseq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : ∀ j, Mesh.Input (ρ j))
    (hdom : ∀ j x, spinTwoPoint (ρ j) x ≤ spinTwoPoint ν x) (ha : Vanishing a) :
    ∃ (k : ℕ → ℕ) (P : FieldLaw 2), StrictMono k ∧
      HasFieldLimit atTop (fun i => law (ρ (k i)) S (probeUnit ν S p) (a (k i))) P := by
  let z (j : ℕ) := varianceUnit _ (hi j).positive.twoPoint_nonneg
  let d (j : ℕ) := (probeUnit ν S p (a j)).val / (z j (a j)).val
  obtain ⟨L, _, hL, _, hcomp⟩ := probe_comparable hν hS hp
  have ht := Ratio.tendsto_atBot_of_vanishing ha
  have hb : ∀ᶠ j in atTop, d j ∈ Set.Icc 0 L⁻¹ := by
    filter_upwards [ht.eventually hcomp, ht.eventually (probe_pos hν hS hp)] with j h hj
    refine ⟨(div_pos (probeUnit ν S p (a j)).property (z j (a j)).property).le, ?_⟩
    have hle := varianceUnit_anti (hi j) (Mesh.input_of_free hν) (hdom j) (a j)
    simp only [d, probeUnit, dite_eq_left hj, div_eq_mul_inv, ← mul_inv_rev]
    exact inv_anti₀ hL (h.1.trans (mul_le_mul_of_nonneg_right hle hj.le))
  obtain ⟨c, _, k, hk, hd⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  obtain ⟨l, P, hl, hP⟩ := box_subseq hS (fun j => hi (k j)) (a ∘ k)
  have hs := fieldLimit_map_smul hP (hd.comp hl.tendsto_atTop)
  refine ⟨k ∘ l, P.map (fun ω => c • ω), hk.comp hl, ?_⟩
  have he (i : ℕ) := law_change (ρ (k (l i))) hS (z (k (l i))) (probeUnit ν S p) (a (k (l i)))
  rw [show (fun i => law (ρ ((k ∘ l) i)) S (probeUnit ν S p) (a ((k ∘ l) i))) =
    _ from funext he]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
