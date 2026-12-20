module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.GridDecay
import NonzeroQFT.Magnetization

/-! The separated two-point estimate of os/angular.md (4) in the
form needed for insertion rows. Both windows can be arbitrary
nonnegative Schwartz functions. The limit is the given field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint summable_norm_latticePoint)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {hg : ∀ x, 0 ≤ spinTwoPoint ν x} {F : Spacing → SpinConfiguration N → Field N}
  {a : ℕ → Spacing} {μ : FieldLaw N} {f g : RealTest} {r : ℝ}

def gridMass (b : Spacing) (f : RealTest) : ℝ :=
  ∑' z : Site, b.val^3 * f (latticePoint b.val z)

theorem gridMass_hasSum (b : Spacing) (f : RealTest) :
    HasSum (fun z => b.val^3 * f (latticePoint b.val z)) (gridMass b f) :=
  ((summable_norm_latticePoint b.property f).of_norm.mul_left _).hasSum

theorem tendsto_gridMass (ha : Vanishing a) (f : RealTest) :
    Tendsto (fun j => gridMass (a j) f) atTop (𝓝 (∫ x, f x)) := by
  have ht := tendsto_grid ha (Complex.continuous_ofReal.comp f.continuous) f
    (by intro x; simp)
  apply tendsto_ofReal_iff.mp
  simpa only [gridMass,Complex.ofReal_tsum,Complex.ofReal_mul,Complex.ofReal_pow,
    Function.comp_apply,Complex.real_smul,integral_complex_ofReal] using ht

def windowPair (μ : FieldLaw N) (i : Fin N) (f g : RealTest) : ℝ :=
  ∫ ω, ω (componentTest i f) * ω (componentTest i g) ∂μ.toMeasure

theorem windowPair_comm (μ : FieldLaw N) (i : Fin N) (f g : RealTest) :
    windowPair μ i f g = windowPair μ i g f := by
  unfold windowPair
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem tendsto_windowPair (hF : IsLatticeField (varianceUnit ν hg) F)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (i : Fin N) (f g : RealTest) :
    Tendsto (fun j => ∫ σ, F (a j) σ (componentTest i f) *
      F (a j) σ (componentTest i g) ∂ν.toMeasure) atTop (𝓝 (windowPair μ i f g)) := by
  have h := (hl.2 2 ![componentTest i f,componentTest i g]).2.2
  simp only [hF.mixedMoment_map] at h
  simpa only [mixedMoment,windowPair,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

private theorem sample_product_nonneg (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hf : ∀ x, 0 ≤ f x) (hp : ∀ y, 0 ≤ g y) (b : Spacing) (x y : Site) :
    0 ≤ sampleCoeff ν b f x * sampleCoeff ν b g y * spinTwoPoint ν (y-x) := by
  have h := (amplitude_pos hg (meshRadius_pos b)).le
  exact mul_nonneg (mul_nonneg (mul_nonneg h (hf _)) (mul_nonneg h (hp _))) (hg _)

theorem windowPair_nonneg (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hF : IsLatticeField (varianceUnit ν hg) F)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (i : Fin N) (hf : ∀ x, 0 ≤ f x) (hp : ∀ y, 0 ≤ g y) :
    0 ≤ windowPair μ i f g := by
  refine ge_of_tendsto (tendsto_windowPair hF hl i f g) (Eventually.of_forall fun j => ?_)
  refine ge_of_tendsto (tendsto_cutoff_pair hF (a j) i f g) (Eventually.of_forall fun S => ?_)
  rw [hs.integral_cutoff_pair ht]
  exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    sample_product_nonneg hg hf hp _ x y) (by positivity)

theorem grid_pair_le (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    (b : Spacing) (i : Fin N) (hf : ∀ x, 0 ≤ f x) (hp : ∀ y, 0 ≤ g y)
    (hr' : 0 < r) (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 → r ≤ dist x y) :
    (∫ σ, F b σ (componentTest i f) * F b σ (componentTest i g) ∂ν.toMeasure) ≤
      gridDecayConstant * (r⁻¹ ^ 3 + r⁻¹) * (gridMass b f * gridMass b g) := by
  let K := gridDecayConstant * (r⁻¹ ^ 3 + r⁻¹)
  have hmf : Tendsto (fun S : Finset Site => ∑ x ∈ S, b.val^3 * f (latticePoint b.val x))
      atTop (𝓝 (gridMass b f)) := gridMass_hasSum b f
  have hmg : Tendsto (fun S : Finset Site => ∑ x ∈ S, b.val^3 * g (latticePoint b.val x))
      atTop (𝓝 (gridMass b g)) := gridMass_hasSum b g
  apply le_of_tendsto_of_tendsto (tendsto_cutoff_pair hF b i f g) ((hmf.mul hmg).const_mul K)
  filter_upwards with S
  rw [hs.integral_cutoff_pair hr.stationary,Finset.sum_mul_sum,Finset.mul_sum]
  refine (div_le_self (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    sample_product_nonneg hg hf hp b x y) (show 1 ≤ (N:ℝ) by exact_mod_cast N.pos)).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  unfold sampleCoeff
  by_cases hx : f (latticePoint b.val x) = 0
  · simp only [hx,mul_zero,zero_mul,le_refl]
  by_cases hy : g (latticePoint b.val y) = 0
  · simp only [hy,mul_zero,zero_mul,le_refl]
  have hb := grid_spinTwoPoint hr hs hg b x y hr' (hsep _ _ hx hy)
  have hm := mul_le_mul_of_nonneg_right hb
    (mul_nonneg (hf (latticePoint b.val x)) (hp (latticePoint b.val y)))
  unfold K
  linarith only [hm]

theorem windowPair_le (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (i : Fin N) (hf : ∀ x, 0 ≤ f x) (hp : ∀ y, 0 ≤ g y)
    (hr' : 0 < r) (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 → r ≤ dist x y) :
    windowPair μ i f g ≤ gridDecayConstant * (r⁻¹ ^ 3 + r⁻¹) *
      ((∫ x, f x) * (∫ y, g y)) :=
  le_of_tendsto_of_tendsto (tendsto_windowPair hF hl i f g)
    (((tendsto_gridMass ha f).mul (tendsto_gridMass ha g)).const_mul _)
    (Eventually.of_forall fun j => grid_pair_le hr hs hF (a j) i hf hp hr' hsep)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
