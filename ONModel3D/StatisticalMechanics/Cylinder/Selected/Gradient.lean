module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Gaussian
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Distance
import Mathlib.Tactic

/-! Single-step estimates for translated block averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory
open High (Torus)
open PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped Topology InnerProductSpace

variable {N L a b d : ℕ+} {β ρ m δ h ε : ℝ}

open Finset
open Typical
open Typical.Sample
open PhaseDiagram.Periodic (blockMean continuous_blockMean)
open FixedCenter.Large.Spectrum (step)

theorem gradient_exp (hβ : 0 < β) (ha : Even a.val) (hb : Even b.val) (hd : Even d.val)
    (c : Fin N) (j : Fin 3) (g : Torus a b d → ℝ) :
    (∫ σ, Real.exp (test (diff c (step (High.box a b d) j)) g σ)
      ∂(torusLaw N β (High.box a b d)).toMeasure) ≤
        Real.exp (1 / (2 * β) * ∑ i, g i ^ 2) := by
  have h := gaussian hβ ha hb hd c 0 c (fun e => if e.2 = j then g e.1 else 0)
  have hz : (Activation.fieldLaw β (High.box a b d) c 0).toMeasure =
      (torusLaw N β (High.box a b d)).toMeasure := by
    simp only [Activation.fieldLaw, ProbabilityMeasure.coe_mk, zero_mul]
    exact tilted_zero _
  rw [hz] at h
  simp only [Fintype.sum_prod_type (α₁ := Torus a b d) (α₂ := Fin 3)] at h
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ite_pow,
    zero_pow (by decide : 2 ≠ 0)] at h
  rw [one_div, ← div_eq_inv_mul]
  exact h

theorem gradient (hβ : 0 < β) (ha : Even a.val) (hb : Even b.val) (hd : Even d.val) (s : ℝ)
    (c : Fin N) (j : Fin 3) {B : Finset (Torus a b d)} (hB : B.Nonempty) :
    (∫ σ, |blockMean B σ c - blockMean B (torusShift (step (High.box a b d) j) σ) c|
      ∂(law N β (High.box a b d) s).toMeasure) ≤
        (3 + 1 / (2 * β)) * (√((B.card : ℝ)⁻¹) + fluctuation (Torus a b d) s) := by
  have hcard : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hB
  have hf (σ : PeriodicConfig N (Torus a b d)) : |source s σ| ≤ (⌊|s|⌋₊ + 1 : ℕ) := by
    push_cast
    exact (source_bound _ _).trans (Nat.lt_floor_add_one _).le
  have h := estimate (continuous_source s) (Nat.succ_pos _) hf
    (continuous_diff c (step (High.box a b d) j)) (by positivity : 0 ≤ 1 / (2 * β))
    (gradient_exp hβ ha hb hd c j) (uniform_nonneg B) (uniform_sum hB) (uniform_sq hB).le
    (stationary_test (stationary N β (High.box a b d) s) c (step (High.box a b d) j)
      (uniform B))
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (inv_pos.mpr hcard)) (fluctuation_nonneg _ s))
    (error_bound _ _ (inv_nonneg.mpr hcard.le))
  simp only [uniform_eq] at h
  exact h

theorem cost_step (N : ℕ+) (hβ : 0 < β)
    (ha : Even a.val) (hb : Even b.val) (hd : Even d.val) (s : ℝ) (j : Fin 3) {B : Finset (Torus a b d)} (hB : B.Nonempty) :
    cost (law N β (High.box a b d) s) B (step (High.box a b d) j) ≤
      coefficient N β * (√((B.card : ℝ)⁻¹) + fluctuation (Torus a b d) s) := by
  let u := step (High.box a b d) j
  let μ := (law N β (High.box a b d) s).toMeasure
  let f (c : Fin N) (σ : PeriodicConfig N (Torus a b d)) :=
    |blockMean B σ c - blockMean B (torusShift u σ) c|
  have hi (c : Fin N) (_ : c ∈ univ) : Integrable (f c) μ := by
    have hc : Continuous (f c) := by
      have hb := (EuclideanSpace.proj c : SpinSpace N →L[ℝ] ℝ).continuous.comp
        (continuous_blockMean N B)
      exact (hb.sub (hb.comp (continuous_torusShift N u))).abs
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono ((continuous_cost N B u).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_finsetSum _ hi) fun σ => ?_).trans ?_
  · exact norm_sum_coord _
  · rw [integral_finsetSum _ hi]
    refine (sum_le_sum fun c _ => gradient hβ ha hb hd s c j hB).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, coefficient, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
end
