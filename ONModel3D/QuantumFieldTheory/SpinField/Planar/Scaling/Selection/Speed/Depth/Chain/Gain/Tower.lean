module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Residual
import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region

/-! A prediction can first update an arbitrary subregion of its strict
interior. A factor observed outside the subregion survives that update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open NonGaussian (betaChi)
open StatisticalMechanics.LayerBridge.Surface (Updates updates_iff)

private theorem gibbsAverage_outside_mul {D : Finset Site} {A F : Observable}
    (ha : Measurable A) (hf : Measurable F) (hd : DependsOn A (D : Set Site)ᶜ)
    (σ : SpinConfiguration 2) :
    gibbsAverage D (F*A) σ = gibbsAverage D F σ * A σ := by
  have he (σ : SpinConfiguration 2) (η : Pattern 2 D) : A (fillRegion D σ η) = A σ := by
    apply hd
    intro x hx
    have hx' : x ∉ D := hx
    simp only [fillRegion,dite_eq_right hx']
  simp only [gibbsAverage_finite (hf.mul ha),gibbsAverage_finite hf,← integral_patternLaw,
    Pi.mul_apply,he,integral_mul_const]

theorem predict_product {D : Finset Site} {R : ℕ} {A F : Observable}
    (hR : 1 ≤ R) (hD : D ⊆ box (R-1)) (ha : Continuous A) (hf : Continuous F)
    (hd : DependsOn A (D : Set Site)ᶜ) :
    prediction (F*A) R ≤
      ∫ σ, |gibbsAverage D F σ| * |A σ| ∂(freeCube R).toMeasure := by
  have hP : IsBoundedObservable (F*A) := .of_continuous (hf.mul ha)
  have hU := hP.gibbsAverage D
  calc
    _ = prediction (gibbsAverage D (F*A)) R := by
      rw [prediction_wall hP.1,prediction_wall hU.1,gibbsAverage_tower hD hP]
    _ ≤ _ := by
      simpa only [gibbsAverage_outside_mul ha.measurable hf.measurable hd,abs_mul] using
        prediction_le_integral hR hU.1 (hU.integrable _)

theorem predict_unweighted {R : ℕ} {A F : Observable} (hR : 1 ≤ R)
    (ha : Continuous A) (hf : Continuous F) :
    prediction (F*A) R ≤ ∫ σ, |F σ| * |A σ| ∂(freeCube R).toMeasure := by
  have hp : IsBoundedObservable (F*A) := .of_continuous (hf.mul ha)
  simpa only [Pi.mul_apply,abs_mul] using prediction_le_integral hR hp.1 (hp.integrable _)

/-- The projection uses the wall at radius `L`, observed in the reference free cube. -/
def projected (L : ℕ) (F : Observable) : ℝ :=
  ∫ σ, |gibbsAverage (box (L-1)) F σ| ∂(freeCube (reference L)).toMeasure

private theorem projected_bound {L : ℕ} {F : Observable} (hL : 1 ≤ L)
    (hF : IsBoundedObservable F) :
    projected L F ≤ ∫ σ, |F σ| ∂(freeCube (reference L)).toMeasure := by
  have hr : 0 < reference L := by unfold reference width; omega
  have hs : L-1 ≤ reference L := by unfold reference width; omega
  have hu : Updates betaChi (box (L-1)) (freeCube (reference L)) :=
    updates_iff.mpr (integral_resample_of_interior betaChi (freeCube_interior hr hs) 0 (exterior 0))
  calc
    _ ≤ ∫ σ, gibbsAverage (box (L-1)) (fun τ => |F τ|) σ ∂(freeCube (reference L)).toMeasure :=
      integral_mono ((hF.gibbsAverage _).abs.integrable _) ((hF.abs.gibbsAverage _).integrable _)
        fun _ => abs_integral_le_integral_abs
    _ = _ := (hu.integral (hF.abs.integrable _)).symm

theorem projected_le {L : ℕ} {F : Observable} (hL : 1 ≤ L) (hf : Continuous F) :
    projected L F ≤ ∫ σ, |F σ| ∂(freeCube (reference L)).toMeasure :=
  projected_bound hL (.of_continuous hf)

theorem projected_product {D : Finset Site} {L : ℕ} {A F : Observable} (hL : 1 ≤ L)
    (hD : D ⊆ box (L-1)) (ha : Continuous A) (hf : Continuous F)
    (hd : DependsOn A (D : Set Site)ᶜ) :
    projected L (F*A) ≤
      ∫ σ, |gibbsAverage D F σ| * |A σ| ∂(freeCube (reference L)).toMeasure := by
  have hP : IsBoundedObservable (F*A) := .of_continuous (hf.mul ha)
  have h := projected_bound hL (hP.gibbsAverage D)
  rw [projected,gibbsAverage_tower hD hP] at h
  simpa only [projected,gibbsAverage_outside_mul ha.measurable hf.measurable hd,abs_mul] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
