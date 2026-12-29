module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneClock.Law

/-! The heat clock includes zero, and its real-time boundary is unitary. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Equator.Loop.Time
open Recovery.Plane (Realization space project planeSpace stationary)
open Recovery.Plane.Embedding (pull translation)
open Recovery.Strong.Mesh (field)
open Selection.Letter.Packet.Field.Annulus (move_zero)
open scoped ComplexConjugate Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {Z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => field S Z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S Z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "C" => clock r hν hS ha hl hn hu hv ht he

private theorem translation_zero : translation hν hS ha hl (0 : Point 2) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  have h : pull (stationary hν hS ha hl 0) x.val = x.val := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving x.val (stationary hν hS ha hl 0)).trans
      (.of_forall fun w => ?_)
    simp only [Function.comp_apply,move_zero]
  change project Q (pull (stationary hν hS ha hl 0) x.val) = x
  rw [h]
  exact Subtype.ext ((planeSpace Q).starProjection_eq_self_iff.mpr x.property)

theorem clock_heat_nonneg {s : ℝ} (hs : 0 ≤ s) :
    C ((s : ℂ) * Complex.I) = translation hν hS ha hl (Pi.single 0 s) := by
  rcases hs.eq_or_lt with rfl | h
  · rw [Complex.ofReal_zero,zero_mul,clock_zero,Pi.single_zero,translation_zero hν hS ha hl]
  · exact clock_heat r hν hS ha hl hn hu hv ht he h

theorem clock_real_unitary (s : ℝ) : C (s : ℂ) ∈ unitary (space Q →L[ℂ] space Q) := by
  rw [Unitary.mem_iff,← clock_star r hν hS ha hl hn hu hv ht he (w := (s : ℂ)) (by simp),
    Complex.conj_ofReal]
  exact ⟨by simpa only [Complex.ofReal_neg,neg_neg] using clock_real_inv r hν hS ha hl hn hu hv ht he (-s),
    clock_real_inv r hν hS ha hl hn hu hv ht he s⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
