module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Reference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Obtain both original-lattice prediction inequalities at one
threshold from the single reference packet and joint annulus
experiments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open Mirror (Image Packet)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

open Stress.Fixed
open Bond.Stationary (Trial)

theorem of_eliminates (ha : Budget.Eliminates ν)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Transport.Flow ν k C := by
  have ht := Current.bounded_twist
  obtain ⟨k,A,hA,h⟩ := Budget.transfer hν hS hp (hb.onClusters hν hp) (fun _ he => he.2)
    ht ha
  obtain ⟨L,hL,_,_,hK,hM,hr⟩ := Length.Remote.peaks ht
  obtain ⟨k',B,_,h'⟩ := hr.vector hν ht hK.le hM (by omega)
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

theorem Reference.transport (ha : Reference ν S p)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Transport.Flow ν k C :=
  of_eliminates (ha.eliminates hν hp hb) hν hp hb

theorem unified (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p)
    (ha : ∀ Q ∈ clusterLaws ν S p, ∃ u, ∃ h : Realizes ν S p u Q, Trial h hS)
    (hr : Reference ν S p) :
    Bond.Recovers ν hS p ∧ ∃ k C, 0 < C ∧ Transport.Flow ν k C := by
  have hb := recovery hν hp hw ha
  exact ⟨hb,hr.transport hν hp hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
