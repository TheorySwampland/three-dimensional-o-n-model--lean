module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Cut

/-! Return the conditional mean at a separating plane to the common
zero plane. The identity uses the full critical Gibbs law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace
open CenterPlane (observed)
open Stiffness.Markov (reindex reindex_symm given stronglyMeasurable_of_dependsOn
  integral_mirror_mul)
open Transfer (plane atPlane preserving)
open Wall (Observable vacuum)
open Mixing (reflection)

abbrev Space := Lp ℝ 2 vacuum

theorem backward (p : ℕ) :
    MeasurePreserving (reindex (N := 2) (Transfer.move p).symm) vacuum vacuum :=
  Transfer.phase.stationary (-(Pi.single 2 (p:ℤ) : Site))

theorem square_integrable (X : Observable) : MemLp X 2 vacuum :=
  MemLp.of_bound X.continuous.aestronglyMeasurable ‖X‖ (.of_forall X.norm_coe_le_norm)

theorem conditional (p : ℕ) (X : Observable) :
    MemLp (given Transfer.law (plane p) X) 2 vacuum :=
  (square_integrable X).condExp (m := observed 2 (plane p)) one_le_two

def wave (p : ℕ) (X : Observable) : Space :=
  ((conditional p X).comp_measurePreserving (backward p)).toLp _

theorem wave_ae (p : ℕ) (X : Observable) :
    ⇑(wave p X) =ᵐ[vacuum] (given Transfer.law (plane p) X) ∘ (reindex (Transfer.move p).symm) :=
  MemLp.coeFn_toLp _

theorem at_wave (p : ℕ) (X : Observable) :
    atPlane p (wave p X) =ᵐ[vacuum] given Transfer.law (plane p) X := by
  filter_upwards [(preserving p).quasiMeasurePreserving.ae (wave_ae p X)] with σ hσ
  exact hσ.trans (congrArg (given Transfer.law (plane p) X) (reindex_symm _ σ))

theorem inner (p : ℕ) (X Y : Observable) :
    ⟪wave p X, wave p Y⟫_ℝ =
      ∫ σ, given Transfer.law (plane p) Y σ * given Transfer.law (plane p) X σ ∂vacuum := by
  have hm : MeasurableEmbedding (reindex (N := 2) (Transfer.move p)) :=
    (reindex (Transfer.move p)).continuous.measurableEmbedding
      (Function.LeftInverse.injective (reindex_symm (Transfer.move p)))
  rw [L2.inner_def,← (preserving p).integral_comp hm]
  refine integral_congr_ae ?_
  filter_upwards [at_wave p X,at_wave p Y] with σ hx hy
  change ⟪atPlane p (wave p X) σ,atPlane p (wave p Y) σ⟫_ℝ = _
  rw [Real.inner_apply,hx,hy,mul_comm]

theorem mirror {p : ℕ} {X Y : Observable}
    (hx : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ)))
    (hy : DependsOn Y (Stiffness.Markov.lower 2 (p:ℤ))) :
    reflection X Y p = ⟪wave p X, wave p Y⟫_ℝ := by
  rw [inner]
  refine Eq.trans ?_ (integral_mirror_mul NonGaussian.Threshold.betaChi_pos Transfer.phase
    (square_integrable Y) (stronglyMeasurable_of_dependsOn hy)
    (square_integrable X) (stronglyMeasurable_of_dependsOn hx))
  exact integral_congr_ae (.of_forall fun _ => mul_comm ..)

theorem below {h p : ℕ} (hp : 1 ≤ p) (K : Kernel ↥(square h)) :
    DependsOn (read h K) (Stiffness.Markov.lower 2 (p:ℤ)) := by
  intro σ τ he
  refine Layer.lower_one K fun z hz => he z ?_
  exact le_trans (show z 2 ≤ (1:ℤ) from hz) (by exact_mod_cast hp : (1:ℤ) ≤ p)

theorem mixed {h t p : ℕ} (hp : 1 ≤ p)
    (K : Kernel ↥(square h)) (J : Kernel ↥(square t)) :
    reflection (read h K) (read t J) p = ⟪wave p (read h K), wave p (read t J)⟫_ℝ :=
  mirror (below hp K) (below hp J)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
