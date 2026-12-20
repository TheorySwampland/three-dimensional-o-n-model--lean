module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Conditional
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Mixture
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Sample the environment with its original marginal, fix the
outside direction to the first axis, and update the finite interior.
The output remains a probability law on the original spin space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Charge (Disc discRadius discRadius_nonneg continuous_discRadius spinProj joinSpin)
open Activation (Record pr continuous_pr)
open Sign (Assignment height)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {D Λ : Finset Site} {β : ℝ}

variable {F : SpinConfiguration N → ℝ}

def alignedExterior (h : i ≠ j) (U : Record i j) (x : Site) : Spin N :=
  joinSpin h (U x,1)

theorem continuous_alignedExterior (h : i ≠ j) : Continuous (alignedExterior h) :=
  continuous_pi fun x => (Charge.continuous_joinSpin h).comp
    ((continuous_apply x).prodMk continuous_const)

theorem pr_alignedExterior (h : i ≠ j) (U : Record i j) : pr i j (alignedExterior h U) = U :=
  funext fun _ => Charge.spinProj_joinSpin _ _ _

theorem coordinate_aligned_first (h : i ≠ j) (U : Record i j) :
    coordinate i (alignedExterior h U) = length U := by
  funext x
  simp [coordinate,alignedExterior,first_join,length]

theorem coordinate_aligned_second (h : i ≠ j) (U : Record i j) :
    coordinate j (alignedExterior h U) = 0 := by
  funext x
  simp [coordinate,alignedExterior,second_join]

def circleLaw (h : i ≠ j) (β : ℝ) (τ : SpinConfiguration N) (W : ↥D → Disc i j) :
    ProbabilityMeasure (↥D → Circle) :=
  let f (z) := weight β D (fun x => (τ x).val) (Charge.joined (↥D) h (W,z))
  ⟨(XY.product (↥D)).tilted (fun z => Real.log (f z)),by
    apply isProbabilityMeasure_tilted
    have hp (z) : 0 < f z := Real.exp_pos _
    simp only [Real.exp_log (hp _)]
    exact (continuous_circleWeight h β τ W).integrable_of_hasCompactSupport (.of_compactSpace _)⟩

theorem integral_circleLaw (h : i ≠ j) (β : ℝ) (τ : SpinConfiguration N)
    (W : ↥D → Disc i j) (F : SpinConfiguration N → ℝ) :
    (∫ z, F (updateSample h τ W z) ∂(circleLaw h β τ W).toMeasure) =
      circleIntegral h β τ W F / circleZ h β τ W := by
  have hp (z) : 0 < weight β D (fun x => (τ x).val) (Charge.joined (↥D) h (W,z)) :=
    Real.exp_pos _
  simp only [circleLaw,ProbabilityMeasure.coe_mk,integral_tilted,Real.exp_log (hp _),
    circleIntegral,circleZ,smul_eq_mul,← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; rw [mul_comm,mul_div_assoc])

def alignedLaw (h : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j) :
    ProbabilityMeasure (SpinConfiguration N) :=
  (circleLaw h β (alignedExterior h U) (inside D U)).map
    (updateSample h (alignedExterior h U) (inside D U))

theorem integral_alignedLaw (h : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j)
    (hf : Continuous F) :
    (∫ τ, F τ ∂(alignedLaw h β D U).toMeasure) =
      regenerate h β D U (alignedExterior h U) F := by
  rw [alignedLaw,ProbabilityMeasure.toMeasure_map,integral_map
    (continuous_updateSample _ _ _).aemeasurable hf.aestronglyMeasurable]
  exact integral_circleLaw h β _ _ _

theorem continuous_alignedLaw (h : i ≠ j) (β : ℝ) (D : Finset Site) :
    Continuous (alignedLaw h β D) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [integral_alignedLaw _ _ _ _ F.continuous]
  have hc := (continuous_regenerate h β D F.continuous).comp
    (continuous_id.prodMk (continuous_alignedExterior h))
  exact hc

def alignedUpdate (h : i ≠ j) (β : ℝ) (D : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) : ProbabilityMeasure (SpinConfiguration N) :=
  mixture _ (measurable_event_of_continuous (continuous_alignedLaw h β D)) (μ.map (pr i j))

theorem integral_alignedUpdate (h : i ≠ j) (β : ℝ) (D : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (hf : Continuous F) :
    (∫ τ, F τ ∂(alignedUpdate h β D μ).toMeasure) =
      ∫ ξ, regenerate h β D (pr i j ξ) (alignedExterior h (pr i j ξ)) F ∂μ.toMeasure := by
  have hc := (continuous_regenerate h β D hf).comp
    (continuous_id.prodMk (continuous_alignedExterior h))
  rw [alignedUpdate,integral_mixture _ _ hf]
  simp only [integral_alignedLaw _ _ _ _ hf,ProbabilityMeasure.toMeasure_map]
  exact integral_map (continuous_pr i j).aemeasurable hc.aestronglyMeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
