module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.GaussianLimit
import NonGaussianQFT.GaussianMoment

/-! If the susceptibility grows at least quadratically, the field in the box
normalization is a bounded multiple of the massless fluctuation. Its fourth
cumulant then vanishes with that of the full Gaussian limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian
open ConstructiveQFT.Model.Ising3D.ScalingLimit (fourth_moment_eq_of_gaussianLaw)
open scoped Topology

variable {β c : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem fourthCumulant_newton {A : LinearMap.BilinForm ℝ (SpinSpace 2)} {μ : FieldLaw 2}
    (h : OrderedPhase.IsNewtonField A μ) (e : SpinSpace 2) (f : RealTest) :
    fourthCumulant μ e (fun _ => f) = 0 := by
  let g := directionalTest e f
  have hx : Measurable (fun ω : Field 2 => ω g) := (continuous_eval_const g).measurable
  rw [fourthCumulant_repeat, sub_eq_zero]
  exact fourth_moment_eq_of_gaussianLaw
    ⟨hx.aemeasurable, IsGaussian.eq_gaussianReal _ (h.gaussian g)⟩ (h.centered g)

theorem fourthCumulant_smul {G : SpinConfiguration 2 → Field 2} (hG : Continuous G)
    (s : ℝ) (e : SpinSpace 2) (f : RealTest) :
    fourthCumulant (ν.map (fun σ => s • G σ)) e (fun _ => f) =
      s ^ 4 * fourthCumulant (ν.map G) e (fun _ => f) := by
  let g := directionalTest e f
  have hm (H : SpinConfiguration 2 → Field 2) (hH : Continuous H) (n : ℕ) :
      (∫ ω, (ω g) ^ n ∂(ν.map H).toMeasure) = ∫ σ, (H σ g) ^ n ∂ν.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map hH.measurable.aemeasurable
      ((continuous_eval_const g).pow n).measurable.aestronglyMeasurable
  have hs : Continuous (fun σ => s • G σ) := hG.const_smul s
  simp only [fourthCumulant_repeat]
  rw [hm _ hs 4, hm _ hs 2, hm _ hG 4, hm _ hG 2]
  have he (n : ℕ) : (∫ σ, ((s • G σ) g) ^ n ∂ν.toMeasure) =
      s ^ n * ∫ σ, (G σ g) ^ n ∂ν.toMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => mul_pow s (G σ g) n)
  rw [he 4, he 2]
  ring

/-- The two normalizations are comparable at every fine spacing. -/
theorem latticeScale_le (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ 2 ≤ susceptibility ν n) {a : Spacing} (ha : a.val ≤ 1) :
    (a.val ^ 3 * (varianceUnit ν hg a).val) / (inverseMesh a).val ^ (-(5 : ℝ) / 2) ≤
      Real.sqrt (32 / c) := by
  set n := meshRadius a with hn
  have hn0 : 0 < n := meshRadius_pos a
  have hr : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have ht : 0 < a.val⁻¹ := inv_pos.mpr a.property
  have hle : a.val⁻¹ ≤ 2 * n := by
    have h₁ := (Nat.lt_floor_add_one a.val⁻¹).le
    have h₂ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn0
    rw [hn, meshRadius_eq_floor ha] at h₂ ⊢
    linarith only [h₁, h₂]
  have hX : 0 < (n : ℝ) ^ 3 * susceptibility ν n :=
    mul_pos (pow_pos hr 3) (susceptibility_pos hg n)
  rw [cell_volume_mul_unit, ← hn, amplitude, show (inverseMesh a).val = a.val⁻¹ from rfl,
    neg_div, Real.rpow_neg ht.le, div_inv_eq_mul, inv_mul_eq_div]
  have hp : a.val⁻¹ ^ ((5 : ℝ) / 2) = Real.sqrt (a.val⁻¹ ^ 5) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  rw [hp, ← Real.sqrt_div (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ hX hc]
  calc
    a.val⁻¹ ^ 5 * c ≤ (2 * n : ℝ) ^ 5 * c := by gcongr
    _ = 32 * ((n : ℝ) ^ 3 * (c * (n : ℝ) ^ 2)) := by ring
    _ ≤ _ := by gcongr; exact h n hn0

/-- The Gaussian limit of the massless fluctuation controls the box
normalization as soon as the susceptibility is bounded below by a square. -/
theorem vanishingFourth_of_quadratic (he : IsErgodicGibbsState β ν) (hb : 0 < β)
    (hm : magnetization ν = 0) (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ 2 ≤ susceptibility ν n) :
    VanishingFourth ν (latticeField (varianceUnit ν hg)) := by
  obtain ⟨A, μ, _, hμ, hl⟩ := OrderedPhase.exists_gaussian_limit_two he hb
  rw [hm] at hl
  intro f _
  let e : SpinSpace 2 := EuclideanSpace.single (0 : Fin 2) 1
  have hr : Tendsto inverseMesh atBot atTop := tendsto_atTop.mpr fun r => by
    filter_upwards [eventually_le_atBot (inverseMesh r)] with a ha
    exact (le_inv_comm₀ r.property a.property).mpr ha
  have h₀ := (Ratio.tendsto_fourthCumulant hl e (fun _ => f)).comp hr
  rw [fourthCumulant_newton hμ] at h₀
  refine (h₀.zero_mul_isBoundedUnder_le (g := fun a : Spacing =>
    ((a.val ^ 3 * (varianceUnit ν hg a).val) / (inverseMesh a).val ^ (-(5 : ℝ) / 2)) ^ 4)
    ?_).congr fun a => ?_
  · refine isBoundedUnder_of_eventually_le (a := Real.sqrt (32 / c) ^ 4) ?_
    filter_upwards [eventually_le_atBot (⟨1, one_pos⟩ : Spacing)] with a ha
    have hn : 0 ≤ (a.val ^ 3 * (varianceUnit ν hg a).val) /
        (inverseMesh a).val ^ (-(5 : ℝ) / 2) :=
      div_nonneg (mul_nonneg (pow_nonneg a.property.le 3) (varianceUnit ν hg a).property.le)
        (Real.rpow_nonneg (inverseMesh a).property.le _)
    rw [Function.comp_apply, Real.norm_of_nonneg (pow_nonneg hn 4)]
    exact pow_le_pow_left₀ hn (latticeScale_le hg hc h ha) 4
  · rw [mul_comm]
    exact (fourthCumulant_smul (OrderedPhase.continuous_fluctuation 0 (inverseMesh a)) _ e f).symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
