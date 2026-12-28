module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mirror.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Product
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift
import MaximalCorrelation.Covariance

/-! Reflection positivity of two replicas throughout the active
temperature interval. The support of each complex observable can
include the reflecting plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open MeasureTheory Collision Collision.Replica
open Collision.Replica.Reflect
open QFTInfra.LatticeMaximalCorrelation (axisReflection sq_le_of_quadratic)
open scoped ComplexConjugate

variable {ν : State} {i : Fin 3} {k : ℤ} {F G : Reflect.Pair → ℂ}

theorem flip_preserving (hν : Active ν) (i : Fin 3) (k : ℤ) :
    MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ axisReflection i k)
      ν.toMeasure ν.toMeasure := by
  have hr := hν.regular.reflection
  exact Critical.HasCubicSymmetry.axis (ν := ν) hr.cubic hr.stationary i k

theorem mirror_preserving (hν : Active ν) (i : Fin 3) (k : ℤ) :
    MeasurePreserving (mirror i k) (ν.toMeasure.prod ν.toMeasure) (ν.toMeasure.prod ν.toMeasure) :=
  (flip_preserving hν i k).prod (flip_preserving hν i k)

theorem integral_mirror {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hν : Active ν) (i : Fin 3) (k : ℤ) (F : Reflect.Pair → E) :
    (∫ z, F (mirror i k z) ∂ν.toMeasure.prod ν.toMeasure) =
      ∫ z, F z ∂ν.toMeasure.prod ν.toMeasure := by
  have h := mirror_preserving hν i k
  let e : Reflect.Pair ≃ᵐ Reflect.Pair :=
    ⟨Function.Involutive.toPerm (mirror i k) (mirror_involutive i k), h.measurable, h.measurable⟩
  exact h.integral_comp e.measurableEmbedding F


theorem form_symm (hν : Active ν) (i : Fin 3) (k : ℤ) (F G : Reflect.Pair → ℂ) :
    form ν i k F G = form ν i k G F := by
  rw [← form_mirror ν i k F G]
  exact (integral_mirror hν i k (fun z => (conj (F (mirror i k z)) * G z).re)).symm

theorem form_sub_self (hν : Active ν) (i : Fin 3) (k : ℤ)
    (hF : Continuous F) (hG : Continuous G) :
    form ν i k (fun z => F z - G z) (fun z => F z - G z) =
      form ν i k F F - 2 * form ν i k F G + form ν i k G G := by
  have hd : Continuous (fun z => F z - G z) := hF.sub hG
  rw [form_sub_left ν i k hF hG hd, form_sub_right ν i k hF hF hG,
    form_sub_right ν i k hG hF hG, form_symm hν i k G F]
  ring


private theorem component_nonneg (hν : Active ν)
    (hF : Local {x | k ≤ 2 * x i} F) {p : ℂ → ℝ} (hp : Continuous p) :
    0 ≤ ∫ z, p (F (mirror i k z)) * p (F z) ∂ν.toMeasure.prod ν.toMeasure := by
  classical
  obtain ⟨A,hA,hAS,hd⟩ := hF.support
  obtain ⟨σ₀⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  let π (σ : SpinConfiguration 2) : SpinConfiguration 2 := fun x => if x ∈ A then σ x else σ₀ x
  have hc : Continuous π := by
    apply continuous_pi
    intro x
    by_cases hx : x ∈ A
    · simpa only [π, ite_eq_left hx] using (continuous_apply x :
        Continuous (fun σ : SpinConfiguration 2 => σ x))
    simp only [π, ite_eq_right hx, continuous_const]
  have hid (σ) : π (π σ) = π σ := by
    funext x
    by_cases hx : x ∈ A <;> simp [π,hx]
  have he (σ) : Set.EqOn (π σ) σ A := fun _ hx => ite_eq_left hx
  refine product_nonneg ν.toMeasure _ π (continuous_flip i k) (flip_involutive i k)
    (flip_preserving hν i k) hc hid ?_ (fun z => p (F z)) (hp.comp hF.continuous)
    (fun σ τ => congrArg p (hd _ _ (he σ) (he τ)))
  intro f hf hπ
  have hl : QFTInfra.LatticeMaximalCorrelation.IsLocalL2 ν.toMeasure A f := by
    refine ⟨hf.measurable, hf.memLp_of_hasCompactSupport (.of_compactSpace _), ?_⟩
    intro σ τ hστ
    have h : π σ = π τ := by
      funext x
      by_cases hx : x ∈ A
      · exact (he σ hx).trans ((hστ x hx).trans (he τ hx).symm)
      simp [π,hx]
    exact (congrFun hπ σ).symm.trans ((congrArg f h).trans (congrFun hπ τ))
  exact (hν.regular.reflection.axis i k A hA hAS f hl).trans_eq
    (integral_congr_ae (.of_forall fun _ => mul_comm _ _))

theorem form_nonneg (hν : Active ν)
    (hF : Local {x | k ≤ 2 * x i} F) : 0 ≤ form ν i k F F := by
  have hi {p : ℂ → ℝ} (hp : Continuous p) :
      Integrable (fun z => p (F (mirror i k z)) * p (F z)) (ν.toMeasure.prod ν.toMeasure) :=
    (((hp.comp hF.continuous).comp (continuous_mirror i k)).mul (hp.comp hF.continuous))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [form, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  rw [integral_add (hi Complex.continuous_re) (hi Complex.continuous_im)]
  exact add_nonneg (component_nonneg hν hF Complex.continuous_re)
    (component_nonneg hν hF Complex.continuous_im)

theorem form_nonneg_below (hν : Active ν)
    (hF : Local {x | 2 * x i ≤ k} F) : 0 ≤ form ν i k F F := by
  rw [← form_mirror ν i k F F]
  exact form_nonneg hν hF.mirror_above


theorem cauchy (hν : Active ν)
    (hF : Local {x | k ≤ 2 * x i} F) (hG : Local {x | k ≤ 2 * x i} G) :
    form ν i k F G ^ 2 ≤ form ν i k F F * form ν i k G G := by
  apply sq_le_of_quadratic
  intro t
  have hf := hF.smul t
  have hg := hf.add hG
  have h := form_nonneg hν hg
  rw [form_add_left ν i k hf.continuous hG.continuous hg.continuous,
    form_add_right ν i k hf.continuous hf.continuous hG.continuous,
    form_add_right ν i k hG.continuous hf.continuous hG.continuous,
    form_smul_left, form_smul_left, form_smul_right, form_smul_right,
    form_symm hν i k G F] at h
  exact h.trans_eq (by ring)

/-- The same estimate with the two supports in the lower half-space. -/
theorem cauchy_below (hν : Active ν)
    (hF : Local {x | 2 * x i ≤ k} F) (hG : Local {x | 2 * x i ≤ k} G) :
    form ν i k F G ^ 2 ≤ form ν i k F F * form ν i k G G := by
  have h := cauchy hν hG.mirror_above hF.mirror_above
  rwa [form_mirror, form_mirror, form_mirror, mul_comm] at h


open Collision.Replica.Free

theorem physical_mirror (hν : Active ν)
    (i : Fin 3) (k : ℤ) (v : Dose) (P N : Legs) :
    physical ν (mirrorDose i k v) (mirrorLegs i k P) (mirrorLegs i k N) =
      physical ν v P N := by
  rw [physical_test, physical_test, ← integral_mirror hν i k (fun z => (test v P N z).re)]
  simp only [test_mirror]

theorem mass_mirror (hν : Active ν) (i : Fin 3) (k : ℤ) (v : Dose) :
    mass ν (mirrorDose i k v) = mass ν v :=
  physical_mirror hν i k v [] []

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
