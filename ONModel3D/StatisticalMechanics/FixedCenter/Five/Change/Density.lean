module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Chart
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Lattice
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Weight
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Fixed
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Partition
import Mathlib.Tactic.Ring

/-! For fixed Gaussian readings the unnormalized density in chart coordinates
is the exponential of `Tangent.H`. All factors independent of those coordinates
are retained as a single positive constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Set Coordinate ProbabilityTheory
open Split (Box base law mass base_weight)
open Linear (replica)

variable {b σ : ℝ}

private theorem noise_factor {d : ℝ} (hb : 0 < b) (hd : 0 < d) (σ A z : ℝ) :
    speed b d z * gaussianPDFReal (radius b d z) (σ ^ 2).toNNReal A =
      gaussianPDFReal 0 (σ ^ 2).toNNReal 0 * Real.exp (Tangent.noise b d σ A z) := by
  rw [Tangent.noise, sub_eq_add_neg, Real.exp_add, Real.exp_log (speed_pos hb hd z)]
  simp only [gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg σ), sub_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero]
  rw [neg_div, show (A - radius b d z) ^ 2 = (radius b d z - A) ^ 2 by ring]
  ring

variable {V E κ : Type} [Fintype V] [Fintype E]
  {d : V → ℝ}

theorem pdf_factor (hb : 0 < b) (hd : Box d) (σ : ℝ) (A z : V → ℝ) :
    Coordinate.weight b d z * Heat.pdf σ (decode b d z) A =
      Heat.pdf σ (0 : V → ℝ) 0 * Real.exp (∑ i, Tangent.noise b (d i) σ (A i) (z i)) := by
  rw [Coordinate.weight, Heat.pdf, Heat.pdf, Real.exp_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => noise_factor hb (hd.pos i) σ (A i) (z i)

theorem copy_factor (u v : E → V) (J : E → ℝ) (hb : 0 < b) (hd : Box d)
    (hσ : 0 < σ) (A : V → ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ z, Coordinate.weight b d z *
      Heat.postDensity (Split.density d (base u v J d)) (law d (base u v J d)) σ A (decode b d z) =
        k * Real.exp (Tangent.logCopy u v J b d σ A z) := by
  let m := base u v J d
  let μ := law d m
  have hw := base_weight u v J d
  have : IsProbabilityMeasure μ := hw.prob hd
  have hZ : 0 < (∏ i, d i) * mass d m := hw.normalizer hd
  have hα := Heat.density_pos μ measurable_id hσ A
  refine ⟨Heat.pdf σ (0 : V → ℝ) 0 / (((∏ i, d i) * mass d m) * Heat.density μ id σ A),
    div_pos (Heat.pdf_pos hσ _ _) (mul_pos hZ hα), fun z => ?_⟩
  have hz : decode b d z ∈ Icc 0 d := interior_subset (decode_mem hb hd.pos z)
  rw [Tangent.logCopy, Angular.F_zero, Angular.F_zero, ← Amplify.log_base,
    Real.exp_add, Real.exp_log (hw.pos _ hz), Heat.postDensity, Split.density]
  dsimp only [μ, m]
  have he := pdf_factor hb hd σ A z
  calc
    _ = base u v J d (decode b d z) /
          (((∏ i, d i) * mass d (base u v J d)) * Heat.density (law d (base u v J d)) id σ A) *
            (Coordinate.weight b d z * Heat.pdf σ (decode b d z) A) := by ring
    _ = _ := by rw [he]; ring

variable [Fintype κ]

theorem weight_stack (b : ℝ) (d : V → ℝ) (z : κ × V → ℝ) :
    Coordinate.weight b (fun p => d p.2) z =
      ∏ a, Coordinate.weight b d (replica z a) :=
  Fintype.prod_prod_type _

theorem stack_factor (u v : E → V) (J : E → ℝ) (hb : 0 < b) (hd : Box d) {τ : κ → ℝ}
    (hτ : ∀ a, 0 < τ a) (A : κ → V → ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ z : κ × V → ℝ, Coordinate.weight b (fun p => d p.2) z *
      (∏ a, Heat.postDensity (Split.density d (base u v J d)) (law d (base u v J d))
        (τ a) (A a) (replica (decode b (fun p => d p.2) z) a)) =
        k * Real.exp (Tangent.H u v J b d τ A z) := by
  choose k hk he using fun a => copy_factor u v J hb hd (hτ a) (A a)
  refine ⟨∏ a, k a, Finset.prod_pos (fun a _ => hk a), fun z => ?_⟩
  rw [weight_stack, Tangent.H, Real.exp_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => he a (replica z a)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
