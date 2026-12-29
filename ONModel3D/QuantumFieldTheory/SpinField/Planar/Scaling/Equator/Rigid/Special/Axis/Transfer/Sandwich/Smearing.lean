module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Geometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Separate time and space in compact test integrals on the physical chain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical.Rotation (Plane)
open MeasureTheory QFTInfra.Foundation
open Probe (points points_time spatialAt)
open Margin.PlaneWord (coordinates coordinates_preserving)

/-- The time and plane coordinates of a finite sequence retain Lebesgue volume. -/
@[expose] noncomputable def pointsEquiv (k : ℕ) : ((Fin k → ℝ) × (Fin k → Plane)) ≃ₜ Config 2 k where
  toEquiv := (coordinates k).toEquiv
  continuous_toFun := Probe.points_continuous k
  continuous_invFun := by
    change Continuous (fun x : Config 2 k =>
      (fun i => (Reading.event (x i)).1,fun i => (Reading.event (x i)).2))
    exact (continuous_pi fun i => continuous_fst.comp (Reading.event.continuous.comp (continuous_apply i))).prodMk
      (continuous_pi fun i => continuous_snd.comp (Reading.event.continuous.comp (continuous_apply i)))

theorem pointsEquiv_apply {k : ℕ} (u : Fin k → ℝ) (y : Fin k → Plane) :
    pointsEquiv k (u,y) = points u y := rfl

theorem points_preserving (k : ℕ) : MeasurePreserving (pointsEquiv k) volume volume :=
  coordinates_preserving k

variable {k : ℕ} {h : (Fin k → ℝ) → ℝ} {φ : (Fin k → Plane) → ℝ}
    {g : Config 2 k → ℝ} {F : Config 2 k → ℂ} {G : (Fin k → ℝ) → ℂ}

theorem time_smear_integral (hmass : (∫ y, φ y) = 1)
    (hg : ∀ u y, g (points u y) = h u * φ y) :
    (∫ X, G (fun i => X i 0) * (g X : ℂ)) = ∫ u, G u * (h u : ℂ) := by
  calc
    _ = ∫ p : (Fin k → ℝ) × (Fin k → Plane), (G p.1 * (h p.1 : ℂ)) * (φ p.2 : ℂ) := by
      rw [← (points_preserving k).integral_comp (pointsEquiv k).toMeasurableEquiv.measurableEmbedding]
      refine integral_congr_ae (.of_forall fun p => ?_)
      rcases p with ⟨u,y⟩
      simp only [pointsEquiv_apply,points_time,hg,Complex.ofReal_mul,mul_assoc]
    _ = _ := by
      rw [Measure.volume_eq_prod,integral_prod_mul (fun u => G u * (h u : ℂ)) (fun y => (φ y : ℂ)),
        integral_complex_ofReal,hmass,Complex.ofReal_one,mul_one]

theorem spatial_smear_integral (hF : Continuous F) (hh : Continuous h) (hφ : Continuous φ)
    (hhc : HasCompactSupport h) (hφc : HasCompactSupport φ) (hmass : (∫ y, φ y) = 1)
    (hg : ∀ u y, g (points u y) = h u * φ y) :
    (∫ X, (∫ y, F (spatialAt X y) * (φ y : ℂ)) * (g X : ℂ)) = ∫ X, F X * (g X : ℂ) := by
  let D (p : (Fin k → ℝ) × (Fin k → Plane)) := h p.1 * φ p.2
  let J (p : (Fin k → ℝ) × (Fin k → Plane)) := F (points p.1 p.2) * (D p : ℂ)
  have hD : Continuous D := (hh.comp continuous_fst).mul (hφ.comp continuous_snd)
  have hDc : HasCompactSupport D := by
    refine HasCompactSupport.of_support_subset_isCompact (hhc.prod hφc) fun p hp => ?_
    change h p.1 * φ p.2 ≠ 0 at hp
    exact ⟨subset_tsupport h (left_ne_zero_of_mul hp),subset_tsupport φ (right_ne_zero_of_mul hp)⟩
  have hJc : HasCompactSupport J :=
    HasCompactSupport.of_support_subset_isCompact hDc fun p hp =>
      subset_tsupport D fun hz => hp (by simp [J,hz])
  have hJ₀ : Continuous J := (hF.comp (Probe.points_continuous k)).mul (Complex.continuous_ofReal.comp hD)
  have hJ := hJ₀.integrable_of_hasCompactSupport (μ := volume) hJc
  let A (u : Fin k → ℝ) := ∫ y, F (points u y) * (φ y : ℂ)
  change (∫ X, A (fun i => X i 0) * (g X : ℂ)) = _
  rw [time_smear_integral (G := A) hmass hg]
  calc
    _ = ∫ u, ∫ y, J (u,y) := by
      refine integral_congr_ae (.of_forall fun u => ?_)
      change (∫ y, F (points u y) * (φ y : ℂ)) * (h u : ℂ) = ∫ y, J (u,y)
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [J,D,Complex.ofReal_mul]
      ring
    _ = ∫ p, J p := by
      rw [Measure.volume_eq_prod] at hJ ⊢
      exact (integral_prod J hJ).symm
    _ = _ := by
      rw [← (points_preserving k).integral_comp (pointsEquiv k).toMeasurableEquiv.measurableEmbedding]
      refine integral_congr_ae (.of_forall fun p => ?_)
      rcases p with ⟨u,y⟩
      simp only [J,D,pointsEquiv_apply,hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
