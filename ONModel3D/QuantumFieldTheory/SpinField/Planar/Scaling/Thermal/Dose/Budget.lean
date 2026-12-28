module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

/-! Simultaneous predictions under a pointwise spectral hypothesis.
The physical test uses a unit of slack for compactness and zero
additional width for the spectral assertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget

open Critical MeasureTheory NonGaussian Stress.Fixed
open Length.Remote (Peaks)
open Transport (Flow magnet)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {f : RealTest} {s : Set ℝ} {K M : ℝ} {L : ℕ}

theorem flow (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s)
    (he : ∀ e ∈ s, e < 11/4) (ht : Current.BoundedTwist)
    (hc : Mirror.Reads ν S f s 1 0)
    (hp : Peaks K M L) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 1 ≤ L) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Flow ν k C := by
  obtain ⟨k,A,hA,h⟩ := transfer hν hS hf hs he ht (eliminates hν hS hf hs he ht hc)
  obtain ⟨k',B,_,h'⟩ := hp.vector hν ht hK hM hL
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget
