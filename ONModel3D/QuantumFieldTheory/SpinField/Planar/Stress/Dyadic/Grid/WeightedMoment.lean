module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedPlan

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # Moment estimates for weighted random-grid readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law} {r p : ℕ}
    {M a B L : ℝ} {w : Weight I}

variable {Ω : Type} [MeasurableSpace Ω] {D : Ω → Table I} {V : Ω → Weight I}

private theorem mean_le (π : ProbabilityMeasure Ω) {F : Ω → Observable}
    (hp : 1 ≤ p) (hm : Measurable fun x : Ω × SpinConfiguration 2 => F x.1 x.2)
    (hL : MemLp (fun x : Ω × SpinConfiguration 2 => F x.1 x.2) p
      (π.toMeasure.prod μ.toMeasure)) :
    let G := fun σ => ∫ ω, F ω σ ∂π.toMeasure
    MemLp G p μ.toMeasure ∧
      lpNorm G p μ.toMeasure ≤ lpNorm (fun x : Ω × SpinConfiguration 2 => F x.1 x.2)
        p (π.toMeasure.prod μ.toMeasure) := by
  let f := fun x : Ω × SpinConfiguration 2 => F x.1 x.2
  let G := fun σ => ∫ ω, F ω σ ∂π.toMeasure
  have hn : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have ht : (p : ℝ≥0∞) ≠ ∞ := by simp
  have hg : Measurable G :=
    (hm.stronglyMeasurable.integral_prod_left' (μ := π.toMeasure)).measurable
  have hf := hL.integrable (by exact_mod_cast hp)
  have hi := hL.integrable_norm_pow'
  have he : ∀ᵐ σ ∂μ.toMeasure,
      ‖G σ‖ ^ p ≤ ∫ ω, ‖f (ω, σ)‖ ^ p ∂π.toMeasure := by
    filter_upwards [hf.prod_left_ae, hi.prod_left_ae] with σ hσ hσ'
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) p).trans ?_
    exact (convexOn_pow (𝕜 := ℝ) p).map_integral_le
      (continuous_pow p).continuousOn isClosed_Ici
      (.of_forall fun _ => norm_nonneg _) hσ.norm hσ'
  have hμ : Integrable (fun σ => ‖G σ‖ ^ p) μ.toMeasure :=
    hi.integral_prod_right.mono_nonneg
      (hg.norm.pow_const _).aestronglyMeasurable
      (.of_forall fun _ => by positivity) he
  dsimp only
  rw [← integrable_norm_rpow_iff hg.aestronglyMeasurable hn ht,
    lpNorm_eq_integral_norm_rpow_toReal hn ht hg.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hn ht hL.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  refine ⟨hμ, Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    ((integral_mono_ae hμ hi.integral_prod_right he).trans_eq ?_) (by positivity)⟩
  exact (integral_prod_symm _ hi).symm

theorem raw_lp (π : ProbabilityMeasure Ω) (hP : MeasurablePlan M D)
    (hT : ∀ ω, Regular ν r a B (D ω))
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : ∀ ω, Bounded (D ω) M L (V ω)) (hm : ∀ n i b, Measurable fun ω => V ω n i b)
    (hp : 1 ≤ p) (hμ : Input ν r μ)
    {D₀ K ℓ : ℝ} (hD : dimension I ≤ D₀ * M ^ 3) (hK : 0 ≤ K) (hℓ : 0 < ℓ) :
    MemLp (raw ν ℓ M K π D V) p μ.toMeasure ∧
      (eLpNorm (raw ν ℓ M K π D V) p μ.toMeasure).toReal ≤
        K * ℓ⁻¹ ^ 3 * (L / 4096 * momentPrice a B D₀ p * M ^ 24) := by
  let F := fun ω => centered ν (root ν M (V ω) (D ω))
  obtain ⟨hi, hj⟩ := centered_joint π hP hT ha hB hM hL hw hm hp hμ
  obtain ⟨hG, hg⟩ := mean_le π (F := F) hp (measurable_centered_with ν hP hm) hi
  refine ⟨hG.const_smul (K * ℓ⁻¹ ^ 3), ?_⟩
  change lpNorm ((K * ℓ⁻¹ ^ 3) • (fun σ => ∫ ω, F ω σ ∂π.toMeasure)) p μ.toMeasure ≤ _
  rw [lpNorm_const_smul, show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ K * ℓ⁻¹ ^ 3)]
  refine mul_le_mul_of_nonneg_left ((hg.trans hj).trans ?_) (by positivity)
  rw [mul_left_comm, mul_assoc (L / 4096) (momentPrice _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (cost_poly ha hB hM hD p) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
