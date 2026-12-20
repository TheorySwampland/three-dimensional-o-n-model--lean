module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FourLegWave
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Reflection

/-! Transfer of the one-site four-leg comparison in os/vector/shear.md,
lines 35–49 and longitudinal-zero/short.md, line 15. The two means and
the two products are continuous tests on the space of configurations. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.Activation (fieldLaw fieldState)
open Spectral (corr)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {e : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The finite comparison at a specified displacement in a periodic quotient. -/
def FieldFourLeg (β : ℝ) (e : Fin N) (x : Site) (U Y : C(Spin N,ℝ))
    {T : Type} [AddCommGroup T] [Fintype T] (π : Site →+ T) (H : ℝ) : Prop :=
  let μ := (fieldLaw β π e H).toMeasure
  (∫ η, U (η 0) ∂μ) = 0 ∧ (∫ η, Y (η 0) ∂μ) = 0 ∧
    |∫ η, U (η 0) * U (η (π x)) ∂μ| ≤ (∫ η, Y (η 0) * Y (η (π x)) ∂μ)^2

/-- Any converging family of periodic field states passes the comparison
to its limit. This also covers coincident sites in a finite quotient. -/
theorem fourLeg_of_field_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → Type} [∀ i, AddCommGroup (T i)] [∀ i, Fintype (T i)]
    {π : ∀ i, Site →+ T i} {H : ι → ℝ} (x : Site) (U Y : C(Spin N,ℝ))
    (ht : Tendsto (fun i => fieldState β (π i) e (H i)) l (𝓝 ν))
    (hfin : ∀ᶠ i in l, FieldFourLeg β e x U Y (π i) (H i)) :
    (∫ σ, U (σ 0) ∂ν.toMeasure) = 0 ∧ (∫ σ, Y (σ 0) ∂ν.toMeasure) = 0 ∧
      |corr ν U x| ≤ (corr ν Y x)^2 := by
  have htest {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
      Tendsto (fun i => ∫ η, F (extendPeriod (π i) η) ∂(fieldLaw β (π i) e (H i)).toMeasure)
        l (𝓝 (∫ σ, F σ ∂ν.toMeasure)) := by
    refine (((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨F,hF⟩ : C(SpinConfiguration N,ℝ))).tendsto ν).comp ht).congr fun i => ?_
    exact integral_periodLaw (π i) (fieldLaw β (π i) e (H i)) hF
  have hmean (A : C(Spin N,ℝ)) :
      Tendsto (fun i => ∫ η, A (η 0) ∂(fieldLaw β (π i) e (H i)).toMeasure)
        l (𝓝 (∫ σ, A (σ 0) ∂ν.toMeasure)) := by
    simpa only [extendPeriod, map_zero] using htest (F := fun σ => A (σ 0))
      (A.continuous.comp (continuous_apply 0))
  have hpair (A : C(Spin N,ℝ)) :
      Tendsto (fun i => ∫ η, A (η 0) * A (η (π i x)) ∂(fieldLaw β (π i) e (H i)).toMeasure)
        l (𝓝 (corr ν A x)) := by
    simpa only [extendPeriod, map_zero, corr] using htest (F := fun σ => A (σ 0) * A (σ x))
      ((A.continuous.comp (continuous_apply 0)).mul (A.continuous.comp (continuous_apply x)))
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (hmean U) tendsto_const_nhds
      (hfin.mono fun _ h => h.1),
    tendsto_nhds_unique_of_eventuallyEq (hmean Y) tendsto_const_nhds
      (hfin.mono fun _ h => h.2.1),
    le_of_tendsto_of_tendsto (hpair U).abs ((hpair Y).pow 2) (hfin.mono fun _ h => h.2.2)⟩

theorem fourLeg_of_dyadic (hν : Face.IsMaximal β e ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (x : Site) (U Y : C(Spin N,ℝ))
    (hfin : ∀ (k : ℕ) (H : ℝ), 0 < H → FieldFourLeg β e x U Y (dyadicProjection k) H) :
    (∫ σ, U (σ 0) ∂ν.toMeasure) = 0 ∧ (∫ σ, Y (σ 0) ∂ν.toMeasure) = 0 ∧
      |corr ν U x| ≤ (corr ν Y x)^2 :=
  fourLeg_of_field_tendsto (T := DyadicTorus) (π := dyadicProjection)
    (H := fun k => 1 / (k + 1 : ℝ)) x U Y (hν.tendsto_dyadic hN hβ)
    (Eventually.of_forall fun k => hfin k _ (by positivity))

open PolynomialField

theorem wave_zero_of_fieldLaw {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}
    (hν : Face.IsMaximal β e ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hw : HasWave (encode N) ν W) (U Y : C(Spin N,ℝ)) (hdeg : DegreeLE 4 (⇑U))
    (hfin : ∀ {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
      (π : Site →+ T) (H : ℝ), 0 < H → ∀ x : Site, FieldFourLeg β e x U Y π H) :
    W U = 0 := by
  have hlim (x : Site) := fourLeg_of_dyadic hν hN hβ x U Y
    (fun k H hH => hfin (dyadicProjection k) H hH x)
  exact wave_zero_of_fourLeg (ergodic_of_pure hν.stationary (hν.pure hN hβ)) hβ hw
    (hν.reflectionPositive hN hβ) U Y hdeg (hlim 0).1 (hlim 0).2.1 (fun x => (hlim x).2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
