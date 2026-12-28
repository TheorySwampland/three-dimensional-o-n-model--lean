module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Trial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free
public import ONModel3D.StatisticalMechanics.CenterPlane.Observed
public import ONModel3D.StatisticalMechanics.Resampling
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Outside
import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit
import ONModel3D.StatisticalMechanics.Stiffness.Markov.Move
import ONModel3D.StatisticalMechanics.LayerChain.Product

/-! Two wall projections for the critical free state. The inner observable
is resampled on a finite region. The exterior observable need not have a
finite resampling region, so its projection is taken on the finite rim. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.CenterPlane
open NonGaussian (betaChi)

abbrev Observable := C(SpinConfiguration 2, ℝ)
abbrev vacuum := (XY.freeState betaChi).toMeasure

/-- The first layer outside the resampled volume. -/
def rim (A : Finset Site) : Finset Site := neighborhood A \ A

/-- The near source belongs to the smaller volume. The far source,
including its normalization at infinity, reads only the exterior of the
larger volume. No rotational symmetry of either source is needed. -/
structure Pair where
  A : Finset Site
  D : Finset Site
  nested : neighborhood A ⊆ D
  X : Observable
  Y : Observable
  near : DependsOn X (A : Set Site)
  far : DependsOn Y (D : Set Site)ᶜ
  near_nonneg : ∀ σ, 0 ≤ X σ
  far_nonneg : ∀ σ, 0 ≤ Y σ

def predict (A : Finset Site) (X : Observable) : Observable :=
  ⟨_, continuous_resample betaChi A X⟩

theorem predict_depends {A : Finset Site} {X : Observable} (h : DependsOn X (A : Set Site)) :
    DependsOn (predict A X) (rim A : Set Site) := by
  obtain ⟨F, hF⟩ := Stiffness.Decouple.exists_observe h
  have hp := Stiffness.Window.dependsOn_resample betaChi (Finset.Subset.refl A) F
  rw [hF] at hp
  exact hp

theorem integrable (X : Observable) : Integrable X vacuum :=
  X.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- DLR against any integrable exterior reading, including an exterior
conditional expectation. -/
theorem pull {A : Finset Site} (X : Observable) {H : SpinConfiguration 2 → ℝ}
    (hm : Measurable H) (hd : DependsOn H (A : Set Site)ᶜ) (hi : Integrable H vacuum) :
    (∫ σ, X σ * H σ ∂vacuum) = ∫ σ, predict A X σ * H σ ∂vacuum := by
  have hX : Integrable (⇑X * H) vacuum :=
    hi.bdd_mul X.continuous.aestronglyMeasurable (.of_forall X.norm_coe_le_norm)
  rw [Stiffness.Markov.integral_mul_condExp (integrable X)
    (measurable_observed hm hd).stronglyMeasurable hX]
  have he : ⇑(predict A X) =ᵐ[vacuum] vacuum[⇑X | observed 2 (A : Set Site)ᶜ] :=
    Critical.Tail.Joining.resample_condExp (XY.freeState_gibbs betaChi) A X
  exact integral_congr_ae (he.mono fun _ h => congrArg (· * _) h.symm)

namespace Pair

variable (p : Pair)

/-- Sites on which both projections can be made without changing a reading. -/
def region : Set Site := (p.D : Set Site) \ (p.A : Set Site)

def front : Observable := predict p.A p.X

/-- The bounded, everywhere nonnegative representative can also be used
under modified laws. -/
def back (σ : SpinConfiguration 2) : ℝ :=
  max 0 (min ‖p.Y‖ ((vacuum[⇑p.Y | observed 2 (rim p.D : Set Site)]) σ))

theorem front_nonneg (σ : SpinConfiguration 2) : 0 ≤ p.front σ := by
  change 0 ≤ resample betaChi p.A p.X σ
  rw [← integral_updateLaw]
  exact integral_nonneg p.near_nonneg

theorem front_depends : DependsOn p.front (rim p.A : Set Site) :=
  predict_depends p.near

theorem back_nonneg (σ : SpinConfiguration 2) : 0 ≤ p.back σ := le_max_left _ _

theorem back_bound (σ : SpinConfiguration 2) : ‖p.back σ‖ ≤ ‖p.Y‖ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (p.back_nonneg σ)]
  exact max_le (norm_nonneg _) (min_le_left _ _)

private theorem back_observed : Measurable[observed 2 (rim p.D : Set Site)] p.back :=
  measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)

theorem back_measurable : Measurable p.back :=
  p.back_observed.mono (observed_le _ _) le_rfl

theorem back_depends : DependsOn p.back (rim p.D : Set Site) :=
  dependsOn_of_observed p.back_observed

theorem back_eq : p.back =ᵐ[vacuum] vacuum[⇑p.Y | observed 2 (rim p.D : Set Site)] := by
  have hn : 0 ≤ᵐ[vacuum] vacuum[⇑p.Y | observed 2 (rim p.D : Set Site)] :=
    condExp_nonneg (.of_forall p.far_nonneg)
  have hb := LayerChain.condExp_abs_le vacuum (observed 2 (rim p.D : Set Site))
    (F := ⇑p.Y) (K := ‖p.Y‖) (fun σ => by rw [← Real.norm_eq_abs]; exact p.Y.norm_coe_le_norm σ)
  filter_upwards [hn, hb] with σ h h'
  exact (congrArg (max (0 : ℝ)) (min_eq_right ((le_abs_self _).trans h'))).trans
    (max_eq_right h)

theorem back_integrable : Integrable p.back vacuum := integrable_condExp.congr p.back_eq.symm

/-- Resample the interior reading first. It then sees only the outer rim,
where the far source can be conditioned. Undoing the first resampling
leaves the original reading paired with the far prediction. -/
theorem pull_back {H : Observable} (hH : DependsOn H (p.D : Set Site)) :
    (∫ σ, H σ * p.Y σ ∂vacuum) = ∫ σ, H σ * p.back σ ∂vacuum := by
  have hD : DependsOn p.back (p.D : Set Site)ᶜ :=
    p.back_depends.mono fun _ hx => (Finset.mem_sdiff.mp hx).2
  rw [pull H p.Y.continuous.measurable p.far (integrable p.Y),
    pull H p.back_measurable hD p.back_integrable]
  have he := Stiffness.Markov.integral_mul_condExp (integrable p.Y)
    (Stiffness.Markov.stronglyMeasurable_of_dependsOn (predict_depends hH))
    (Stiffness.Markov.integrable_mul (integrable p.Y) (predict p.D H))
  simp_rw [mul_comm (predict p.D H _)]
  exact he.trans (integral_congr_ae (p.back_eq.mono fun _ h => congrArg (· * _) h.symm))

/-- The source product and the product of its two wall projections have
identical readings on the entire intervening volume. -/
theorem middle {H : Observable} (hH : DependsOn H p.region) :
    (∫ σ, p.X σ * p.Y σ * H σ ∂vacuum) =
      ∫ σ, p.front σ * p.back σ * H σ ∂vacuum := by
  have hA : DependsOn (⇑(p.Y * H)) (p.A : Set Site)ᶜ := by
    intro σ τ he
    exact congrArg₂ (· * ·)
      (p.far fun x hx => he x (fun h => hx (p.nested (subset_neighborhood p.A h))))
      (hH fun x hx => he x hx.2)
  have hD : DependsOn (⇑(p.front * H)) (p.D : Set Site) := by
    intro σ τ he
    exact congrArg₂ (· * ·)
      (p.front_depends fun x hx => he x (p.nested (Finset.mem_sdiff.mp hx).1))
      (hH fun x hx => he x hx.1)
  have he := pull p.X (p.Y * H).continuous.measurable hA (integrable (p.Y * H))
  have he' := p.pull_back hD
  simp only [ContinuousMap.mul_apply, ← mul_assoc] at he
  simp only [ContinuousMap.mul_apply, mul_right_comm _ (H _)] at he'
  exact he.trans he'

theorem total :
    (∫ σ, p.front σ * p.back σ ∂vacuum) = ∫ σ, p.X σ * p.Y σ ∂vacuum := by
  simpa using (p.middle (H := 1) fun _ _ _ => rfl).symm

end Pair
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
