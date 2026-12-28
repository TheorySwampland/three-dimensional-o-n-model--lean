module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Resample
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-! Average a single endpoint over its own heated Gibbs kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology
open Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (hole hole_subset hole_neighborhood)
open scoped InnerProductSpace

variable {r : ℕ} {β : ℝ} {u : Site}

def coordinate (u : Site) (j : Fin 2) : C(SpinConfiguration 2, ℝ) :=
  ⟨fun σ => (σ u).val j, (EuclideanSpace.proj j).continuous.comp (continuous_apply u).subtypeVal⟩

def face (β : ℝ) (r : ℕ) (u : Site) (j : Fin 2) :=
  resample β (hole r u) (coordinate u j)

theorem face_continuous (β : ℝ) (r : ℕ) (u : Site) (j : Fin 2) :
    Continuous (face β r u j) :=
  continuous_resample _ _ _

theorem face_depends (β : ℝ) (hr : 0 < r) (u : Site) (j : Fin 2) :
    DependsOn (face β r u j) (move u (box r) : Set Site) := by
  intro σ τ h
  have hn (x : Site) (hx : x ∈ neighborhood (hole r u)) : σ x = τ x :=
    h x (hole_neighborhood hr u hx)
  have hm : u ∈ hole r u := Shell.Arm.center _ _
  have he (η : Pattern 2 (hole r u)) :
      coordinate u j (fillRegion (hole r u) σ η) = coordinate u j (fillRegion (hole r u) τ η) := by
    change (fillRegion (hole r u) σ η u).val j = (fillRegion (hole r u) τ η u).val j
    rw [fillRegion, fillRegion, dite_eq_left hm, dite_eq_left hm]
  simp only [face, resample, finiteExpectation, he, weight_eq_of_neighborhood hn]

private theorem charge {Λ : Finset Site} (hb : 0 ≤ β) (p : XY.Charge ↥Λ)
    (z : Circle) (σ : SpinConfiguration 2) :
    |resample β Λ (observe (XY.chargeTest p z)) σ| ≤
      readings (XY.plusLaw β Λ) (observe (XY.chargeTest p 1)) := by
  let μ := updateLaw β Λ σ
  obtain ⟨v, hv⟩ := XY.exists_align (XY.moment μ p)
  rw [← integral_updateLaw]
  change |readings μ (observe (XY.chargeTest p z))| ≤ _
  rw [XY.readings_charge]
  have hn := Complex.abs_re_le_norm (XY.moment μ p * (z : ℂ))
  rw [norm_mul, Circle.norm_coe, mul_one] at hn
  refine hn.trans ?_
  rw [← Complex.ofReal_re ‖XY.moment μ p‖, ← hv, ← XY.readings_charge]
  simp only [μ, readings, XY.plusLaw, integral_updateLaw]
  exact XY.resample_charge_le hb le_rfl (Finset.Subset.refl Λ) p v σ

theorem face_bound (hb : 0 ≤ β) (r : ℕ) (u : Site) (j : Fin 2) (σ : SpinConfiguration 2) :
    |face β r u j σ| ≤ arm β (box (r - 1)) 0 := by
  let y : ↥(hole r u) := ⟨u, Shell.Arm.center _ _⟩
  let e : Spin 2 := exterior j u
  have he : coordinate u j = observe (XY.chargeTest (XY.evaluation y) (XY.point e)⁻¹) := by
    apply ContinuousMap.ext
    intro τ
    change (τ u).val j = XY.re (XY.point (τ u) * (XY.point e)⁻¹)
    rw [← div_eq_mul_inv, ← XY.inner_eq]
    simp only [e, exterior]
    erw [EuclideanSpace.inner_single_right]
    simp
  unfold face
  rw [he, ← Dose.arm_translate β (box (r - 1)) u]
  exact (charge hb _ _ _).trans_eq (Dose.arm_charge β y).symm

theorem face_insert (β : ℝ) (r : ℕ) (u : Site) (j : Fin 2)
    {Y : Stress.Fixed.Observable} (hY : IsBoundedObservable Y)
    (he : ∀ σ η, Y (fillRegion (hole r u) σ η) = Y σ) :
    (∫ σ, face β r u j σ * Y σ ∂(XY.freeState β).toMeasure) =
      ∫ σ, (σ u).val j * Y σ ∂(XY.freeState β).toMeasure := by
  have hc := (coordinate_bounded u j).mul hY
  rw [integral_update_of_gibbs (XY.freeState_gibbs β) (hole r u) (hc.integrable _)]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change face β r u j σ * Y σ = ∫ τ, (τ u).val j * Y τ ∂(updateLaw β (hole r u) σ).toMeasure
  rw [updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_fill _ σ).measurable.aemeasurable hc.1.aestronglyMeasurable]
  simp only [face, resample, ← integral_patternLaw, he, integral_mul_const]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint
end
