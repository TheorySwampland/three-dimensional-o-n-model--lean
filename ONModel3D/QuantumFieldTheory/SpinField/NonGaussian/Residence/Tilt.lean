module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Harmonic
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Direction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.OppositeAxes

/-! Positivity of the two-endpoint insertion restricted to observables
of the squared amplitudes. At fixed amplitudes the two endpoints insert
an ordinary two-point moment of a ferromagnetic sign system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram Critical Critical.AxialComparison
open scoped Topology InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

private theorem finite_tilt (x y : E → V) {J : E → ℝ} (hJ : 0 ≤ J) (a b : V)
    {F : (V → ℝ) → ℝ} (hc : Continuous F) (hf : ∀ u, 0 ≤ F u) :
    0 ≤ ∫ η, (η a).val 0 * (η b).val 0 * F (fun i => (η i).val 0 ^ 2) *
      planarWeight x y J (planarCoords η) ∂spinProduct 2 V := by
  classical
  let z : Fin 2 → V := ![a,b]
  let H (p : (V → ℝ) × (V → ℝ)) :=
    planarInsertion x y J z Fin.elim0 p * F (fun i => p.1 i ^ 2)
  have hH : Continuous H := (continuous_planarInsertion x y J z Fin.elim0).mul
    (hc.comp (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).pow 2))
  have hh (η : V → Spin 2) : H (planarCoords η) =
      (η a).val 0 * (η b).val 0 * F (fun i => (η i).val 0 ^ 2) *
        planarWeight x y J (planarCoords η) := by
    simp only [H,planarInsertion,Fin.prod_univ_two,z,Matrix.cons_val_zero,Matrix.cons_val_one,
      Finset.univ_eq_empty,Finset.prod_empty,mul_one,planarCoords]
    ring
  simp_rw [← hh]
  apply nonneg_of_mul_nonneg_right _ (signCount_pos V)
  rw [integral_planar_average hH]
  refine integral_nonneg fun u => ?_
  have hz : 0 ≤ signReading x y J z u := mul_nonneg
    (Finset.prod_nonneg fun _ _ => radius_nonneg u _)
    (sign_expectation_nonneg _ (bondStrength_nonneg x y hJ u) _)
  have hw : 0 ≤ amplitudeWeight x y J u :=
    (mul_pos (signPartition_pos x y J u) (signPartition_pos x y J _)).le
  have he (s t : V → Bool) : H (signedPair u s t) =
      planarInsertion x y J z Fin.elim0 (signedPair u s t) * F (fun i => (u i).val) := by
    simp only [H,signedPair,Amplitude.signed_sq]
  simp only [he,← Finset.sum_mul,sum_planarInsertion,signReading_empty,mul_one]
  exact mul_nonneg (mul_nonneg hz hw) (hf _)

def source (a b : Site) (σ : SpinConfiguration 2) : ℝ :=
  (σ a).val 0 * (σ b).val 0

theorem continuous_source (a b : Site) : Continuous (source a b) := by
  have hx (x : Site) : Continuous (fun σ : SpinConfiguration 2 => (σ x).val 0) :=
    (EuclideanSpace.proj _).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  exact (hx a).mul (hx b)

theorem source_nonneg {β : ℝ} (hb : 0 < β) (a b : Site)
    {F : (Site → ℝ) → ℝ} (hc : Continuous F) (hf : ∀ u, 0 ≤ F u) :
    0 ≤ ∫ σ, source a b σ * F (fun x => (σ x).val 0 ^ 2) ∂(XY.freeState β).toMeasure := by
  have hu := uniqueIsotropic_two hb
  rw [XY.freeState_eq_isotropic hb.le hu]
  let H (σ : SpinConfiguration 2) := source a b σ * F (fun x => (σ x).val 0 ^ 2)
  have hH : Continuous H := (continuous_source a b).mul (hc.comp (continuous_pi fun x =>
    ((EuclideanSpace.proj _).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply x))).pow 2))
  have ht := hu.tendsto_torus (l := atTop) (p := dyadicProjection)
    (tendsto_const_nhds (x := β)) eventually_injOn_dyadic
  have hlim := (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨H,hH⟩ : C(SpinConfiguration 2,ℝ))).continuousAt.tendsto.comp ht
  refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  let p := dyadicProjection k
  let T := DyadicTorus k
  change 0 ≤ ∫ σ, H σ ∂(torusState 2 β p).toMeasure
  rw [torusState,integral_periodLaw p _ hH,integral_torusLaw]
  apply div_nonneg _ (torusPartition_pos 2 β p).le
  let u (e : T × Fin 3) := e.1
  let v (e : T × Fin 3) := e.1 + p (Pi.single e.2 1)
  have hw (η : PeriodicConfig 2 T) :
      torusWeight β p η = planarWeight u v (fun _ => β) (planarCoords η) := by
    rw [planarWeight_inner]
    simp only [torusWeight,torusEnergy,Fintype.sum_prod_type,Finset.mul_sum,u,v]
    rfl
  simp only [hw]
  exact finite_tilt u v (J := fun _ => β) (fun _ => hb.le) (p a) (p b)
    (F := fun r => F (r ∘ p)) (hc.comp (continuous_pi fun i => continuous_apply (p i)))
    (fun _ => hf _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
