module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar.Transfer

/-! Assemble the scalar transfer and the independent one-charge
estimate at their common threshold. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar

open Critical MeasureTheory NonGaussian Stress.Fixed
open Transport (Flow magnet)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {f : RealTest} {s : Set ℝ} {α : ℝ}

theorem flow (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s)
    (he : ∀ e ∈ s, e < 11/4) (ht : Current.BoundedTwist)
    (ha : 0 < α) (hc : Eliminates ν α)
    (hv : ∃ (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ l m, k ≤ l → l ≤ m → ∀ Y : Observable, IsScalarProbe Y →
        DependsOn Y (box (l/2) : Set Site) → ∀ x ∈ box (l/2), ∀ i : Fin 2,
        prediction (fun σ => Y σ * (σ x).val i) m ≤
          C * (magnet ν m / magnet ν l) * prediction (fun σ => Y σ * (σ x).val i) l) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Flow ν k C := by
  obtain ⟨k,A,hA,h⟩ := transfer hν hS hf hs he ht ha hc
  obtain ⟨k',B,_,h'⟩ := hv
  refine ⟨max 1 (max k k'),max A B,hA.trans_le (le_max_left ..),?_,?_⟩
  · intro l m hl hm F hF h₁ h₂
    have hk := (le_max_left k k').trans ((le_max_right ..).trans hl)
    exact (h _ _ hk hm F hF h₁ h₂).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..)
        (div_nonneg (Unit.p_nonneg ..) (Unit.p_nonneg ..))) (prediction_nonneg ..))
  · intro l m hl hm F hF h₁ x hx i
    have hk := (le_max_right k k').trans ((le_max_right ..).trans hl)
    have hl' : 0 < l := (le_max_left ..).trans hl
    exact (h' _ _ hk hm F hF h₁ x hx i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..)
        (div_nonneg (Transport.magnet_pos hν (hl'.trans_le hm)).le
          (Transport.magnet_pos hν hl').le)) (prediction_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar
