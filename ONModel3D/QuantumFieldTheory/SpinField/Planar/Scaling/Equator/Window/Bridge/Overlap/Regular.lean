module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Pair
import Mathlib.Tactic.Linarith

/-! The critical susceptibility ratio suffices for the mask-independent square bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Thermal.Dose (arm)
open Window.Prediction (Profile)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {η L M : ℝ}

/-- A strict critical comparison supplies the prediction profile
without any comparison between temperatures. -/
theorem profile_regular (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ R, NonGaussian.Charge.Regular (boxSum μ) (3/2 + η) L R) :
    ∃ D C ν : ℝ, 1 ≤ D ∧ Profile (fun t => D * Window.Prediction.magnetic μ t) C ν ∧
      ∀ t, arm betaChi (box t) 0 ≤ D * Window.Prediction.magnetic μ t := by
  obtain ⟨D,hD,ha⟩ := Window.Prediction.arm_envelope hμ (Window.Prediction.one_arm hμ ht)
  have hh : ∀ R, NonGaussian.Charge.Regular (boxSum μ) (3/2 + min η (1/2)) L R := by
    intro R r hr hrR
    have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
    have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
    have he := Real.rpow_le_rpow_of_exponent_ge (div_pos hr' hR)
      ((div_le_one hR).mpr (Nat.cast_le.mpr hrR))
      (show 3/2 + min η (1/2) ≤ 3/2 + η from add_le_add le_rfl (min_le_left ..))
    exact (hg R r hr hrR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hL.le) (boxSum_pos hμ R).le)
  obtain ⟨C,h⟩ := Window.Prediction.magnetic_profile hμ hL
    (show 3/2 < 3/2 + min η (1/2) from lt_add_of_pos_right _ (lt_min hη (by norm_num)))
    (by linarith only [min_le_right η (1/2)]) hh hD
  exact ⟨D,C,_,hD,h,ha⟩

theorem calibration_regular (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ R, NonGaussian.Charge.Regular (boxSum μ) (3/2 + η) L R) :
    ∃ D C ν, Bridge.Calibration μ D C ν := by
  obtain ⟨D,C,ν,hD,h,ha⟩ := profile_regular hμ ht hη hL hg
  exact ⟨D,C,ν,hμ,hD,h,ha⟩

/-- The critical-only interface for the finite-box mask estimate. -/
theorem uniform_regular (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ R, NonGaussian.Charge.Regular (boxSum μ) (3/2 + η) L R) (hm : 0 < M) :
    ∃ γ F : ℝ, 1 < γ ∧ 0 < F ∧ ∀ {B : ℕ}, 1 ≤ B → ∀ (y : Site) (Λ : Finset Site),
      move y (box (20*B)) ⊆ Λ → ∀ R : Finset (Site × Site), R.card ≤ 343 →
      ∃ K : Site → Site → ℝ, (∀ x z, 0 ≤ K x z) ∧
        (∑ x ∈ move y (box (7*B)), ∑ z ∈ move y (box (7*B)), K x z ^ γ) ≤
          F*(B:ℝ)^6 ∧
        ∀ {I : Type} [Fintype I] (A : Channel ↥Λ I), (∀ i, 0 ≤ A.amp i) →
          (∀ u, A.price u ≤ M / boxSum μ B) → ∀ i j (x z : ↥Λ),
          x.val ∈ move y (box (7*B)) → z.val ∈ move y (box (7*B)) →
          A.moment (freeGraph betaChi_pos.le Λ) (observedSites Λ (R.biUnion rect))
            i j x z 2 ≤ K x.val z.val * (boxSum μ B / (B:ℝ)^3)^2 := by
  obtain ⟨D,C,ν,hD,h,ha⟩ := profile_regular hμ ht hη hL hg
  obtain ⟨F,hF,hK⟩ := uniform_profile hμ hD h ha hm 343
  exact ⟨exponent ν,F,exponent_gt h.lower h.upper,hF,hK⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
