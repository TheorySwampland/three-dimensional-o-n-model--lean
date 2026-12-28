module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Removal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Signed
import NonzeroQFT.AngularVolume

/-!
# Overlapping magnetic windows

A single real component fixes the covariance unit. The full mixed moments
obey the pairing bound before the diagonals are removed. The bound for the
density follows independently by shrinking separated positive tests.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

open Critical Critical.Interaction Collision MeasureTheory NonGaussian.Pairing QFTInfra.Foundation
open FirstZero.Ball (RealWord integrate)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config isOpen_setOf_injective_config)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {M : MomentFamily 2} {K : Kernel 2} {n : ℕ}

section Comparison

variable (hb : WordBound μ) (hm : RepresentsMoments μ M) (hs : RepresentsSeparated M K)
    (ha : ∀ u v : RealTest, Integrable (fun x : Point 2 × Point 2 =>
      powerKernel Δ x.1 x.2 * u x.1 * v x.2))
    (hu : ∀ u v : RealTest, (∫ ω, ω (componentTest 0 u) * ω (componentTest 0 v) ∂μ.toMeasure) =
      ∫ x : Point 2 × Point 2, powerKernel Δ x.1 x.2 * u x.1 * v x.2)

include hb hm hs ha hu

/-- Absolute integrability holds even for noncompact Schwartz products. -/
theorem kernel_integrable (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    Integrable (fun x : Config 2 n => K n l x * ∏ i, f i (x i)) := by
  have hmK := (hs n l).1.continuousOn.aestronglyMeasurable (μ := volume)
    (isOpen_setOf_injective_config 2 n).measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem (s := {x : Config 2 n | Function.Injective x})
    (ae_injective_config n)] at hmK
  have hc : Continuous (fun x : Config 2 n => ∏ i, f i (x i)) :=
    continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)
  refine (wick_density Δ l f ha).1.mono (hmK.mul hc.aestronglyMeasurable) ?_
  filter_upwards [ae_injective_config n] with x hx
  have h₀ := kernel_nonneg hm hs hb l x hx
  have h₁ := kernel_le hm hs hb hu l x hx
  simp only [norm_mul, Real.norm_of_nonneg h₀, Real.norm_of_nonneg (h₀.trans h₁)]
  exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)

/-- No contact terms remain on products of compactly supported tests.
The comparison concerns the full field law, including coinciding windows. -/
theorem integral_of_wordBound (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    Integrable (fun x : Config 2 n => K n l x * ∏ i, f i (x i)) ∧
      mixedMoment μ (fun i => componentTest (l i) (f i)) =
        ∫ x : Config 2 n, K n l x * ∏ i, f i (x i) := by
  let W (x : Config 2 n) := pairSum (sameColor l (fun i j => powerKernel Δ (x i) (x j)))
    Finset.univ
  have hi := kernel_integrable hb hm hs ha hu l
  have hw (g : Fin n → RealTest) : Integrable (fun x => W x * ∏ i, g i (x i)) :=
    (wick_density Δ l g ha).1
  have hc (g : Fin n → RealTest) (hg : ∀ i x, 0 ≤ g i x) :
      0 ≤ RealWord μ l g ∧ RealWord μ l g ≤ integrate W g := by
    obtain ⟨h₀, h₁⟩ := hb.comparison l hg
    refine ⟨h₀, h₁.trans_eq ?_⟩
    have he : axisKernel μ g = fun i j =>
        ∫ x : Point 2 × Point 2, powerKernel Δ x.1 x.2 * g i x.1 * g j x.2 :=
      funext fun i => funext fun j => hu (g i) (g j)
    rw [he]
    exact (wick_density Δ l g ha).2.symm
  exact ⟨hi f, integral_signed hm l hi (fun _ => integral_nonneg hm hs l W hi hw hc) f hf⟩

end Comparison

/-- The lattice scaling limit in the real two-point unit admits integration
against arbitrary overlapping compact windows in every spin component. -/
theorem integral (h : Collision.Input ν S z μ Δ) (hm : RepresentsMoments μ M)
    (hs : RepresentsSeparated M K)
    (ha : ∀ u v : RealTest, Integrable (fun x : Point 2 × Point 2 =>
      powerKernel Δ x.1 x.2 * u x.1 * v x.2))
    (hu : ∀ u v : RealTest, (∫ ω, ω (componentTest 0 u) * ω (componentTest 0 v) ∂μ.toMeasure) =
      ∫ x : Point 2 × Point 2, powerKernel Δ x.1 x.2 * u x.1 * v x.2)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    Integrable (fun x : Config 2 n => K n l x * ∏ i, f i (x i)) ∧
      mixedMoment μ (fun i => componentTest (l i) (f i)) =
        ∫ x : Config 2 n, K n l x * ∏ i, f i (x i) :=
  integral_of_wordBound (wordBound h) hm hs ha hu l f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
