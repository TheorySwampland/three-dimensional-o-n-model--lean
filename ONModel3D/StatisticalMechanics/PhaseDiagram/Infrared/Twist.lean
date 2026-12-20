module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Secant

/-! A finite change of variables in a Gibbs state. Site-dependent rotations
preserve the product of sphere measures. The change of energy counts each
bond meeting the resampled region once, including crossing bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

def twist (U : Site → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (σ : SpinConfiguration N) : SpinConfiguration N :=
  fun x => rotatePoint (U x) (σ x)

theorem continuous_twist (U : Site → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    Continuous (twist U) :=
  continuous_pi fun x => (continuous_rotatePoint (U x)).comp (continuous_apply x)

def twistPattern (U : Site → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (Λ : Finset Site) :
    Pattern N Λ ≃ₜ Pattern N Λ :=
  Homeomorph.piCongrRight fun x : ↥Λ => rotateSpin (U x.val)

theorem twistPattern_measurePreserving (U : Site → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (Λ : Finset Site) :
    MeasurePreserving (twistPattern U Λ) (reference N Λ) (reference N Λ) :=
  measurePreserving_pi (fun _ : ↥Λ => sphereLaw N) (fun _ => sphereLaw N)
    (f := fun x => rotateSpin (U x.val)) (fun x => rotateSpin_measurePreserving (U x.val))

theorem twist_fill (Λ : Finset Site) (U : Site → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hU : ∀ x ∉ Λ, U x = LinearIsometryEquiv.refl ℝ _)
    (σ : SpinConfiguration N) (η : Pattern N Λ) :
    twist U (fillRegion Λ σ η) = fillRegion Λ σ (twistPattern U Λ η) := by
  funext x
  by_cases hx : x ∈ Λ
  · simp only [twist,fillRegion,dite_eq_left hx]
    rfl
  · simp only [twist,fillRegion,dite_eq_right hx,hU x hx]
    rfl

theorem finiteExpectation_twist (β : ℝ) (Λ : Finset Site)
    (U : Site → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hU : ∀ x ∉ Λ, U x = LinearIsometryEquiv.refl ℝ _)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    finiteExpectation β Λ (fun x => (σ x).val)
      (fun η => F (twist U (fillRegion Λ σ η)) *
        Real.exp (β * (Pressure.energy N (incidentBonds Λ) (twist U (fillRegion Λ σ η)) -
          Pressure.energy N (incidentBonds Λ) (fillRegion Λ σ η)))) =
      finiteExpectation β Λ (fun x => (σ x).val) (fun η => F (fillRegion Λ σ η)) := by
  unfold finiteExpectation
  dsimp only
  apply congrArg (· / Pressure.Z β Λ σ)
  refine Eq.trans ?_ ((twistPattern_measurePreserving U Λ).integral_comp
    (twistPattern U Λ).measurableEmbedding
    (fun η => F (fillRegion Λ σ η) * weight β Λ (fun x => (σ x).val) η))
  apply integral_congr_ae
  filter_upwards with η
  rw [twist_fill Λ U hU,mul_assoc,Pressure.weight_energy,Pressure.weight_energy,
    ← Real.exp_add,← mul_add,sub_add_cancel]

theorem integral_twist (hg : IsGibbsState β μ) (Λ : Finset Site)
    (U : Site → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hU : ∀ x ∉ Λ, U x = LinearIsometryEquiv.refl ℝ _)
    (F : SpinConfiguration N → ℝ) (hF : Continuous F) :
    (∫ σ, F (twist U σ) * Real.exp (β * (Pressure.energy N (incidentBonds Λ) (twist U σ) -
      Pressure.energy N (incidentBonds Λ) σ)) ∂μ.toMeasure) = ∫ σ, F σ ∂μ.toMeasure := by
  let E := Pressure.energy N (incidentBonds Λ)
  let G : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => F (twist U σ) * Real.exp (β * (E (twist U σ) - E σ)),
      (hF.comp (continuous_twist U)).mul (continuous_const.mul
        ((E.continuous.comp (continuous_twist U)).sub E.continuous)).rexp⟩
  change readings μ G = readings μ ⟨F,hF⟩
  rw [gibbs_reading hg Λ G,gibbs_reading hg Λ ⟨F,hF⟩]
  apply integral_congr_ae
  filter_upwards with σ
  rw [readings,readings,integral_updateLaw,integral_updateLaw]
  exact finiteExpectation_twist β Λ U hU F σ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
