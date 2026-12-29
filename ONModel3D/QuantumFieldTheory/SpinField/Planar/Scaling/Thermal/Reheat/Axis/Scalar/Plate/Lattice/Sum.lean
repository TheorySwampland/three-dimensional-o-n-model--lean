module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
public import MaximalCorrelation.Definition
import Mathlib.Tactic.Ring

/-! Complex combinations of finitely many real spin readings.
Both the linear readings and the reflected squares pass to their
continuum values by finite summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

local notation "Ω" => SpinConfiguration 2

def combine (Z : Probe → Ω → ℝ) (c : Probe →₀ ℂ) (σ : Ω) : ℂ :=
  ∑ p ∈ c.support, c p * (Z p σ : ℂ)

def Positive (F : Ω → ℂ) : Prop :=
  ∃ A : Finset Site, (∀ x ∈ A, 0 < x 0) ∧ DependsOn F (A : Set Site)

theorem continuous_combine {Z : Probe → Ω → ℝ} (hz : ∀ p, Continuous (Z p))
    (c : Probe →₀ ℂ) : Continuous (combine Z c) :=
  continuous_finsetSum _ fun p _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (hz p))

theorem positive_combine {Z : ℕ → Probe → Ω → ℝ}
    (hz : ∀ p, ∀ᶠ n in atTop, ∃ A : Finset Site, (∀ x ∈ A, 0 < x 0) ∧
      DependsOn (Z n p) (A : Set Site)) (c : Probe →₀ ℂ) :
    ∀ᶠ n in atTop, Positive (combine (Z n) c) := by
  classical
  filter_upwards [(eventually_all_finset c.support).mpr fun p _ => hz p] with n hn
  choose! S hS hu using hn
  refine ⟨c.support.biUnion S,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hx
    exact hS p hp x hx
  intro σ τ he
  exact Finset.sum_congr rfl fun p hp =>
    congrArg (fun v : ℝ => c p * (v:ℂ))
      (hu p hp fun x hx => he x (Finset.mem_biUnion.mpr ⟨p,hp,hx⟩))

private theorem linear_integral (μ : Measure Ω) [IsFiniteMeasure μ]
    {Z : Probe → Ω → ℝ} (hz : ∀ p, Continuous (Z p)) (c : Probe →₀ ℂ)
    {X : Ω → ℂ} (hx : Continuous X) :
    (∫ σ, X σ * combine Z c σ ∂μ) =
      ∑ p ∈ c.support, c p * (∫ σ, X σ * (Z p σ : ℂ) ∂μ) := by
  have hi (p : Probe) : Integrable (fun σ => c p * (X σ * (Z p σ : ℂ))) μ :=
    (continuous_const.mul (hx.mul (Complex.continuous_ofReal.comp (hz p)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [combine,Finset.mul_sum,mul_left_comm (X _) (c _)]
  rw [integral_finsetSum _ (fun p _ => hi p)]
  simp_rw [integral_const_mul]

private theorem reflected_integral (μ : Measure Ω) [IsFiniteMeasure μ]
    {Z : Probe → Ω → ℝ} (hz : ∀ p, Continuous (Z p)) (c : Probe →₀ ℂ) (q : Probe) :
    (∫ σ, conj (combine Z c (σ ∘ axisReflection 0 0)) * (Z q σ : ℂ) ∂μ) =
      ∑ p ∈ c.support, conj (c p) * ((∫ σ, Z p (σ ∘ axisReflection 0 0) * Z q σ ∂μ : ℝ):ℂ) := by
  have hs : Continuous (fun σ : Ω => σ ∘ axisReflection 0 0) :=
    continuous_pi fun _ => continuous_apply _
  have hi (p : Probe) :
      Integrable (fun σ : Ω => conj (c p) *
        ((Z p (σ ∘ axisReflection 0 0) : ℂ) * (Z q σ : ℂ))) μ :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp ((hz p).comp hs)).mul
      (Complex.continuous_ofReal.comp (hz q)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [combine,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun p _ => hi p)]
  simp_rw [integral_const_mul,← Complex.ofReal_mul,integral_complex_ofReal]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ν : ℕ → ProbabilityMeasure Ω} {Z : ℕ → Probe → Ω → ℝ}
    {X : ℕ → Ω → ℝ} {v : Probe → E} {f : Probe → ℂ}

theorem linear_limit (hz : ∀ n p, Continuous (Z n p))
    (hx : ∀ᶠ n in atTop, Continuous (X n))
    (hf : ∀ p, Tendsto (fun n => ((∫ σ, X n σ * Z n p σ ∂(ν n).toMeasure : ℝ):ℂ))
      atTop (𝓝 (f p))) (c : Probe →₀ ℂ) :
    Tendsto (fun n => ∫ σ, (X n σ : ℂ) * combine (Z n) c σ ∂(ν n).toMeasure)
      atTop (𝓝 (Finsupp.linearCombination ℂ f c)) := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  refine (tendsto_finsetSum c.support fun p _ => (hf p).const_mul (c p)).congr' ?_
  filter_upwards [hx] with n hn
  erw [linear_integral _ (hz n) c (Complex.continuous_ofReal.comp hn)]
  simp only [Function.comp_apply,← Complex.ofReal_mul,integral_complex_ofReal]

theorem reflected_limit (hz : ∀ n p, Continuous (Z n p))
    (hv : ∀ p q, Tendsto (fun n =>
      ((∫ σ, Z n p (σ ∘ axisReflection 0 0) * Z n q σ ∂(ν n).toMeasure : ℝ):ℂ))
        atTop (𝓝 ⟪v p,v q⟫_ℂ)) (c : Probe →₀ ℂ) :
    Tendsto (fun n => (∫ σ, conj (combine (Z n) c (σ ∘ axisReflection 0 0)) *
      combine (Z n) c σ ∂(ν n).toMeasure).re)
        atTop (𝓝 (‖Finsupp.linearCombination ℂ v c‖^2)) := by
  have hs : Continuous (fun σ : Ω => σ ∘ axisReflection 0 0) :=
    continuous_pi fun _ => continuous_apply _
  let V := Finsupp.linearCombination ℂ v c
  have hp (q : Probe) : Tendsto (fun n =>
      ∫ σ, conj (combine (Z n) c (σ ∘ axisReflection 0 0)) * (Z n q σ : ℂ) ∂(ν n).toMeasure)
        atTop (𝓝 ⟪V,v q⟫_ℂ) := by
    simp only [V,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_smul_left]
    refine (tendsto_finsetSum c.support fun p _ =>
      (hv p q).const_mul (conj (c p))).congr fun n => ?_
    exact (reflected_integral _ (hz n) c q).symm
  have h : Tendsto (fun n => ∫ σ,
      conj (combine (Z n) c (σ ∘ axisReflection 0 0)) * combine (Z n) c σ ∂(ν n).toMeasure)
      atTop (𝓝 ⟪V,V⟫_ℂ) := by
    change Tendsto _ _ (𝓝 ⟪V,Finsupp.linearCombination ℂ v c⟫_ℂ)
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,inner_smul_right]
    refine (tendsto_finsetSum c.support fun q _ => (hp q).const_mul (c q)).congr fun n => ?_
    exact (linear_integral _ (hz n) c
      (Complex.continuous_conj.comp ((continuous_combine (hz n) c).comp hs))).symm
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact (Complex.continuous_re.tendsto _).comp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
