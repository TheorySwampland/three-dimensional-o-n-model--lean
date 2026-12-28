module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Decoder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Distance

/-! The approximation error is the L¹ distance between the joint
density of the original Gaussian measurements and that of the
private reconstruction. All integrals below are finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open StatisticalMechanics.FixedCenter.Five
open Sensor (LocalWord)
open Change (free)
local notation "Ω" => SpinConfiguration 2

variable {A E I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [Fintype I] {v c : Site} {L n : ℕ} {π : Measure E} [IsProbabilityMeasure π]
    (P : Sensor A c L) (T : E → I × Fin 2 → Observable)
    (hm : ∀ i, Measurable fun p : E × Ω => T p.1 i p.2)
local notation "Y" => (I × Fin 2 → ℝ)

variable (D : Decoder (LocalWord A n v) (E × (I × Fin 2 → ℝ)) (π.prod volume))

def residual (p : E × Y) (σ : Ω) :=
  |D.weight p * (P.slice n v σ).mass (D.word p) - Heat.pdf 1 (Posterior.table (T p.1) σ) p.2|

def error (p : E × Y) := ∫ σ, residual P T D p σ ∂(free c L v).toMeasure

include hm

theorem integrable_residual : Integrable (fun q : Ω × (E × Y) => residual P T D q.2 q.1)
    ((free c L v).toMeasure.prod (π.prod volume)) := by
  let μ := (free c L v).toMeasure
  let W (u : Ω × E) := Posterior.table (T u.2) u.1
  have hw : Measurable W := Measurable.of_eval fun i => (hm i).comp measurable_swap
  have ht : Integrable (fun q : (Ω × E) × Y => Heat.pdf 1 (W q.1) q.2)
      ((μ.prod π).prod volume) := by
    simpa only [one_mul] using Heat.integrable_posterior_density (μ.prod π) hw one_pos
      (f := fun _ => 1) measurable_const (integrable_const _)
  have hp := (measurePreserving_prodAssoc μ π (volume : Measure Y)).symm _
  have hy : Measurable fun u : LocalWord A n v × Ω => (P.slice n v u.2).mass u.1 :=
    measurable_from_prod_countable_right fun w => (P.slice_test w).1
  have hf := hy.comp ((D.measurable.comp (measurable_snd (α := Ω))).prodMk measurable_fst)
  have hi := (D.integrable.comp_snd μ).mul_bdd hf.aestronglyMeasurable (c := 1)
    (.of_forall fun q => (Real.norm_eq_abs _).le.trans ((P.slice_test (D.word q.2)).2 q.1))
  exact (hi.sub (hp.integrable_comp_of_integrable ht)).abs

theorem integrable_error : Integrable (error P T D) (π.prod volume) :=
  (integrable_residual P T hm D).integral_prod_right

theorem error_eq :
    (∫ p, error P T D p ∂π.prod volume) =
      ∫ σ, ∫ p, residual P T D p σ ∂π.prod volume ∂(free c L v).toMeasure :=
  (integral_integral_swap (f := fun σ p => residual P T D p σ)
    (integrable_residual P T hm D)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel
end
