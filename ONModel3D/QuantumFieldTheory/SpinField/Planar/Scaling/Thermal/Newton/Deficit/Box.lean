module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Gap

/-! At each single temperature the squared covariance between
separated subboxes is bounded by a constant times the actual negative
fourth cumulant of their containing box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian.Mesh (boxVariance boxDeficit boxReading)
open Planar.Current (standardCurvature)

variable {A B : Finset Site} {r R : ℕ} {t C : ℝ}

def between (β : Band) (A B : Finset Site) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, spinTwoPoint (XY.freeState β) (y - x)

theorem flux_pair (β : Band) (A B : Finset Site) (t : ℝ) (i : Fin (2 : ℕ+)) :
    (∫ σ, flux A i t σ * flux B i t σ ∂(XY.freeState β).toMeasure) =
      t ^ 2 * (between β A B / 2) := by
  have hc (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val i :=
    (EuclideanSpace.proj i).continuous.comp (continuous_spin 2 x)
  have hi (x y : Site) : Integrable (fun σ : SpinConfiguration 2 => (σ x).val i * (σ y).val i)
      (XY.freeState β).toMeasure :=
    ((hc x).mul (hc y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : SpinConfiguration 2) :
      flux A i t σ * flux B i t σ =
        t ^ 2 * ∑ x ∈ A, ∑ y ∈ B, (σ x).val i * (σ y).val i := by
    rw [flux,flux,mul_mul_mul_comm,← sq,Finset.sum_mul_sum]
  simp only [he,integral_const_mul,between]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y)),
    Finset.sum_div]
  refine congrArg (t ^ 2 * ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [integral_finsetSum _ (fun y _ => hi x y),Finset.sum_div]
  simp only [(input β).symmetric.coordinate_pair (input β).reflected.stationary]
  norm_num

theorem flux_second (β : Band) (R : ℕ) (t : ℝ) (i : Fin (2 : ℕ+)) :
    (∫ σ, flux (box R) i t σ ^ 2 ∂(XY.freeState β).toMeasure) =
      t ^ 2 * boxVariance (XY.freeState β) R := by
  have he := (input β).symmetric.swap_integral (box R) (fun _ => 1) i 0
    (g := fun x => x ^ 2) (continuous_id.pow 2)
  simp only [weightedSpin_apply,one_mul] at he
  simp only [flux,mul_pow,integral_const_mul,boxVariance,boxReading,he]

theorem box_bound (β : Band) (ha : A ⊆ box R) (hb : B ⊆ box R)
    (ha' : A ⊆ box r) (hb' : ∀ x ∈ B, x ∉ box (4 * r))
    (hr : 2 ≤ r) (ht : 0 ≤ t) :
    t ^ 2 * between β A B ≤
      12 * standardCurvature r + t ^ 4 * boxDeficit (XY.freeState β) R / 3 := by
  have hu := infinite ha hb ha' hb' hr (in_band β.property).1.le β.property.2 ht
  have h4 : (∫ σ, flux (box R) 0 t σ ^ 4 ∂(XY.freeState β).toMeasure) =
      t ^ 4 * (∫ σ, boxReading R σ ^ 4 ∂(XY.freeState β).toMeasure) := by
    simp only [flux,mul_pow,integral_const_mul,boxReading]
  dsimp only at hu
  rw [flux_pair,flux_second,flux_second,sub_self,add_zero,h4] at hu
  unfold boxDeficit
  linarith only [hu]

/-- Optimize the applied strength after taking the spin volume
limit. This bound involves no constants depending on the temperature. -/
theorem square_le (β : Band) (ha : A ⊆ box R) (hb : B ⊆ box R)
    (ha' : A ⊆ box r) (hb' : ∀ x ∈ B, x ∉ box (4 * r))
    (hr : 2 ≤ r) (hC : 0 < C) (hc : standardCurvature r ≤ C) (hp : 0 < between β A B) :
    between β A B ^ 2 ≤ 16 * C * boxDeficit (XY.freeState β) R := by
  let t := Real.sqrt (24 * C / between β A B)
  have he : t ^ 2 = 24 * C / between β A B := Real.sq_sqrt (by positivity)
  have ht := box_bound β ha hb ha' hb' hr (show 0 ≤ t from Real.sqrt_nonneg _)
  rw [show 4 = 2*2 by decide,pow_mul,he,div_mul_cancel₀ _ hp.ne'] at ht
  have hl : 12 * C ≤ (24 * C / between β A B) ^ 2 * boxDeficit (XY.freeState β) R / 3 :=
    by linarith only [ht,hc]
  field_simp at hl
  linarith only [hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit
end
