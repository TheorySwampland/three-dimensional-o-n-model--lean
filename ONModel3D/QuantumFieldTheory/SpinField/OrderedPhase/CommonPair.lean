module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Isotropy
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Newton
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MomentContinuity
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonContinuity
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.AmplitudeForm
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! The two terms in real polarization have equal coefficients by
lattice inversion about the midpoint. The resulting real coefficient
is fixed before the choice of a convergent sequence of field laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Critical (RealTest)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {μ : FieldLaw N} {R : ℕ → Scale}

def HasNewtonPairs (μ : FieldLaw N) (M : SpinSpace N → SpinSpace N → ℝ) : Prop :=
  ∀ (b c : SpinSpace N) (f g : RealTest),
    (∫ ω, ω (directionTest b f) * ω (directionTest c g) ∂μ.toMeasure) =
      M b c * newtonPair f g

theorem newtonPairs_of_compact {M : SpinSpace N → SpinSpace N → ℝ}
    (hc : Continuous (fun p : SpinTest N × SpinTest N => ∫ ω, ω p.1 * ω p.2 ∂μ.toMeasure))
    (hm : ∀ (b c : SpinSpace N) (f g : RealTest), HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
      (∫ ω, ω (directionTest b f) * ω (directionTest c g) ∂μ.toMeasure) =
        M b c * newtonPair f g) : HasNewtonPairs μ M := by
  intro b c f g
  let P (f g : RealTest) :=
    (∫ ω, ω (directionTest b f) * ω (directionTest c g) ∂μ.toMeasure) =
      M b c * newtonPair f g
  refine SchwartzMap.dense_hasCompactSupport.induction (P := fun v => P v g) ?_
    (isClosed_eq (hc.comp ((directionTest b).continuous.prodMk continuous_const))
      ((continuous_newtonPair_left g).const_mul _)) f
  intro u hu
  exact SchwartzMap.dense_hasCompactSupport.induction (P := P u) (fun v hv => hm b c u v hu hv)
    (isClosed_eq (hc.comp (continuous_const.prodMk (directionTest c).continuous))
      ((continuous_newtonPair_right u).const_mul _)) g

theorem integral_pair_add
    (hi : ∀ (n : ℕ) (g : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ j, ω (g j)) μ.toMeasure)
    (f f' g g' : SpinTest N) :
    (∫ ω, ω (f + f') * ω (g + g') ∂μ.toMeasure) =
      (∫ ω, ω f * ω g ∂μ.toMeasure) + (∫ ω, ω f * ω g' ∂μ.toMeasure) +
      ((∫ ω, ω f' * ω g ∂μ.toMeasure) + ∫ ω, ω f' * ω g' ∂μ.toMeasure) := by
  have h := integrable_field_pair hi
  simp only [map_add]
  simp only [add_mul]
  simp only [mul_add]
  rw [integral_add (by exact (h f g).add (h f g')) (by exact (h f' g).add (h f' g')),
    integral_add (h f g) (h f g'),integral_add (h f' g) (h f' g')]

theorem exists_common_newtonPairs (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) :
    ∃ M : SpinSpace N → SpinSpace N → ℝ, ∀ {R : ℕ → Scale} {μ : FieldLaw N},
      Tendsto R atTop atTop →
      HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ →
        HasNewtonPairs μ M := by
  choose A _ hA using Spectral.exists_newton_coefficient hr
  refine ⟨fun b c => (A (b+c) - A b - A c)/2,?_⟩
  intro R μ hR hl
  refine newtonPairs_of_compact (continuous_field_pair he hβ hR hl) ?_
  intro b c f g hf hg
  have hdiag (x : SpinSpace N) := hA x hR hl (Rotation.rotationalVariance he hβ hr hR hl x)
    f g hf hg
  have hadd := hdiag (b + c)
  rw [directionTest_add_left,directionTest_add_left,integral_pair_add (fun n v => (hl.2 n v).1),
    hdiag b,hdiag c,
    Rotation.field_pair_exchange hr hl c b f g hf hg] at hadd
  linarith only [hadd]

theorem laplace_separated (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (b : SpinSpace N) (i : Fin 3) {n : ℕ} (f : RealTest) (g : Fin n → SpinTest N)
    (hf : HasCompactSupport (⇑f)) (hg : ∀ j, HasCompactSupport (⇑(g j)))
    (hF : ∀ x : Point 2, 0 ≤ x i → f x = 0)
    (hG : ∀ j (x : Point 2), x i ≤ 0 → g j x = 0) :
    (∫ ω, ω (directionTest b (negativeLaplace f)) * (∏ j, ω (g j)) ∂μ.toMeasure) = 0 :=
  Spectral.laplace_mul_prod_zero hr hR hl (Rotation.rotationalVariance he hβ hr hR hl b)
    i f g hf hg hF hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
