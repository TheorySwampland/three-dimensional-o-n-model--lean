module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Inner
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Identify the deleted-volume wall test under the original finite Gibbs law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Deletion

open Critical MeasureTheory StatisticalMechanics Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report

local notation "Ω" => SpinConfiguration 2

theorem hole_inside {s : ℕ} (hs : 0 < s) : neighborhood (box (s / 2)) ⊆ box s :=
  (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))

/-- The inner comparison supplies a bounded test under the deleted free law.
Multiplying by the deletion weight expresses its pairing in the original law. -/
theorem finite {r s : ℕ} {C : ℝ} {X : Observable}
    (hb : InnerBound 1 s r C) (hr : 0 < r) (hrs : r ≤ s) (hC : 0 ≤ C)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site)) :
    ∃ F : Observable, IsBoundedObservable F ∧ DependsOn F (shell s : Set Site) ∧
      (∀ σ, |F σ| ≤ C * prediction X r) ∧
      ∀ H : Observable, IsBoundedObservable H → DependsOn H (shell s : Set Site) →
        (∫ σ, gibbsAverage (box s) X σ * H σ ∂(freeCube s).toMeasure) =
          ∫ σ, (gibbsAverage (box s) (holeWeight (box (s / 2))) σ /
            (∫ τ, holeWeight (box (s / 2)) τ ∂(freeCube s).toMeasure)) * F σ * H σ
            ∂(freeCube s).toMeasure := by
  obtain ⟨F, hF, hf, hB, he⟩ := hb.weight le_rfl hr hrs hC hX hx
  refine ⟨F, hF, hf, hB, fun H hH hH' => ?_⟩
  let V := box (4 * s)
  let b := holeWeight (box (s / 2))
  let μ := freeCube s
  let m := ∫ σ, b σ ∂μ.toMeasure
  let U := gibbsAverage (box s) b
  let Y := gibbsAverage (box s) X
  have hs := hr.trans_le hrs
  have hm : 0 < m := integral_holeWeight_pos _ _
  have hBorel : IsBoundedObservable b := .of_continuous (holeWeight_continuous _)
  have hnear := freeCube_interior hs (le_refl s)
  have hd : shell s ⊆ V \ box s :=
    Finset.sdiff_subset_sdiff (Cut.box_subset (by omega)) (Finset.Subset.refl _)
  have ho : (shell s : Set Site) ⊆ (box s : Set Site)ᶜ :=
    fun _ h => (Finset.mem_sdiff.mp h).2
  have hc : shell s ⊆ V \ box (s / 2) :=
    hd.trans (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Cut.box_subset (by omega)))
  have hFH : DependsOn (fun σ => F σ * H σ) (shell s : Set Site) :=
    fun _ _ h => congrArg₂ (· * ·) (hf h) (hH' h)
  have hleft : (∫ σ, X σ * H σ ∂μ.toMeasure) =
      ∫ σ, Y σ * H σ ∂μ.toMeasure := integral_free_update hnear hX hH (hH'.mono ho)
  have htest : (∫ σ, X σ * H σ ∂μ.toMeasure) =
      ∫ σ, F σ * H σ ∂(freeLaw (V \ box (s / 2))).toMeasure := by
    have hh : DependsOn H (↑(box (4 * 1 * s) \ box s) : Set Site) := by
      simpa only [mul_one] using hH'.mono (Finset.coe_subset.mpr hd)
    simpa only [one_mul, annulus, mul_one, V, μ] using he H hH hh
  have hcut : (∫ σ, (F σ * H σ) * b σ ∂μ.toMeasure) =
      m * ∫ σ, F σ * H σ ∂(freeLaw (V \ box (s / 2))).toMeasure :=
    integral_holeWeight ((hole_inside hs).trans ((subset_neighborhood _).trans hnear))
      (hF.mul hH) (hFH.mono (Finset.coe_subset.mpr hc))
  have hright : (∫ σ, b σ * (F σ * H σ) ∂μ.toMeasure) =
      ∫ σ, U σ * (F σ * H σ) ∂μ.toMeasure :=
    integral_free_update hnear hBorel (hF.mul hH) (hFH.mono ho)
  apply mul_left_cancel₀ hm.ne'
  change m * (∫ σ, Y σ * H σ ∂μ.toMeasure) =
    m * ∫ σ, U σ / m * F σ * H σ ∂μ.toMeasure
  rw [← hleft, htest, ← hcut]
  simp_rw [mul_comm (F _ * H _) (b _)]
  rw [hright, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  field_simp [hm.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Deletion
