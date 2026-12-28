module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cumulant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Noise
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-! A local observation averaged over all its true Gaussian noises. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open Mesh.Grid

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Axis → Fin 2 → Ω → ℝ} {i : I} {b : Axis}

local notation "Noise" => (I × Fin 2 → ℝ)

variable {c B : ℝ} {X : Ω → ℝ}

/-- The prior is the posterior of a table without observations. -/
theorem Controlled.abs_moment (hx : Controlled ν c B X)
    (hc : 0 < c) (hB : 1 ≤ B) (d : ℕ) :
    Integrable (fun ω => |X ω| ^ d) ν.toMeasure ∧
      (∫ ω, |X ω| ^ d ∂ν.toMeasure) ≤ momentCost c B d := by
  let S : Empty → Ω → ℝ := Empty.elim
  have hs (j : Empty) : Controlled ν c B (S j) := nomatch j
  have h := hx.bound hc hB hs 0 d
  have he (ω : Ω) : likelihood S 0 ω = 1 := by simp [likelihood]
  have hr : size (0 : Empty → ℝ) = 1 := by simp [size]
  simpa only [he, mul_one, hr, Real.sqrt_one, one_pow, integral_const,
    probReal_univ, one_smul] using And.intro h.integrable h.le

/-- Noise-averaged cumulant as a function of the unperturbed table.
Only the hidden spin signals enter the argument. -/
def meanMixed (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ)
    (V : I → Axis → Fin 2 → Ω → ℝ) (n : ℕ) (i : Fin n → I) (b : Fin n → Axis)
    (x : Noise) : ℝ :=
  ∫ ξ, mixed ν S V (x + ξ) n i b ∂noise I

theorem measurable_meanMixed (ν : ProbabilityMeasure Ω)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    Measurable (meanMixed ν S V n i b) := by
  have hm : Measurable (fun p : Noise × Noise => mixed ν S V (p.1 + p.2) n i b) :=
    (measurable_mixed ν hS hV n i b).comp (measurable_fst.add measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := noise I)).measurable

theorem mixed_sq_noise (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (x ξ : Noise) :
    mixed ν S V (x + ξ) n i b ^ 2 ≤
      mixedCost c B ^ 2 * (5 * dimension I) ^ 6 * (1 + twelfth x + twelfth ξ) := by
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (mixed_bound hc hB hS hV _ n i b) 2).trans ?_
  rw [mul_pow, ← pow_mul, mul_assoc (mixedCost c B ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  cases isEmpty_or_nonempty I
  · norm_num [size, dimension, twelfth]
  · exact size_six x ξ

theorem meanMixed_sq (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (x : Noise) :
    meanMixed ν S V n i b x ^ 2 ≤ mixedCost c B ^ 2 * (5 * dimension I) ^ 6 *
      (1 + twelfth x + Fintype.card (I × Fin 2) * noiseMoment) := by
  let f (ξ : Noise) := mixed ν S V (x + ξ) n i b
  let M (ξ : Noise) := mixedCost c B ^ 2 * (5 * dimension I) ^ 6 *
    (1 + twelfth x + twelfth ξ)
  have hm : Measurable f :=
    (measurable_mixed ν (fun u => (hS u).measurable)
      (fun k a j => (hV k a j).measurable) n i b).comp (measurable_const.add measurable_id)
  have hi : Integrable M (noise I) :=
    ((integrable_const (1 + twelfth x)).add (noise_integral I).1).const_mul _
  have hu : Integrable (fun ξ => f ξ ^ 2) (noise I) := hi.mono_nonneg
    (hm.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)
    (.of_forall (mixed_sq_noise hc hB hS hV n i b x))
  have hj := StatisticalMechanics.Stiffness.Stem.sq_integral_le
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hu)
  refine hj.trans ((integral_mono hu hi (mixed_sq_noise hc hB hS hV n i b x)).trans_eq ?_)
  unfold M
  rw [integral_const_mul, integral_add (integrable_const _) (noise_integral I).1,
    integral_const, probReal_univ, one_smul, (noise_integral I).2]

/-- The posterior prior need not be the law used to supply the
unperturbed input. The input coordinates only need twelfth moments. -/
theorem memLp_meanMixed_of_twelfth {E : Type} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {X : E → (I × Fin 2 → ℝ)}
    (hX : Measurable X) (hi : ∀ u, Integrable (fun t => X t u ^ 12) μ)
    (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    MemLp (fun t => meanMixed ν S V n i b (X t)) 2 μ := by
  have hm := (measurable_meanMixed ν (fun k => (hS k).measurable)
    (fun k a j => (hV k a j).measurable) n i b).comp hX
  have ht : Integrable (fun t => twelfth (X t)) μ := integrable_finsetSum _ fun u _ => hi u
  have hu := (((integrable_const (1 : ℝ)).add ht).add
    (integrable_const (Fintype.card (I × Fin 2) * noiseMoment))).const_mul
      (mixedCost c B ^ 2 * (5 * dimension I) ^ 6)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  exact hu.mono_nonneg (hm.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun t => meanMixed_sq hc hB hS hV n i b (X t))

theorem memLp_meanMixed (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    MemLp (fun ω => meanMixed ν S V n i b (fun u => S u ω)) 2 ν.toMeasure := by
  refine memLp_meanMixed_of_twelfth (X := fun ω u => S u ω)
    (Measurable.of_eval fun u => (hS u).measurable) (fun u => ?_) hc hB hS hV n i b
  simpa only [Even.pow_abs (show Even 12 by decide)] using
    ((hS u).abs_moment hc hB 12).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
