module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection.Comparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The paid crossing and the entrance use precisely the same inverse temperature.
This estimate is uniform over the sampling belt and every exterior time penalty. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Bridge Equator.Window.Bridge.Transit
open NonGaussian.Bridge (History freeGraph)
open NonGaussian.Relative (clock)
open Record.Contact (around around_mem)

def Protected (L : ℕ) (K : ℝ) : Prop :=
  ∀ (β : Length.Band) (i : ℕ), (2:ℝ)^i * Thermal.m β ≤ 1 → ∀ {Λ U : Finset Site} (z : Site) (f : Site → ↥Λ),
    (∀ x ∈ U, (f x).val = x) → around z (L*2^i) ⊆ U →
    ∀ a b : ↥Λ, a.val ∉ around z (L*2^i) → b.val ∉ around z (L*2^i) →
    ∀ t : ℝ, 0 ≤ t →
    let μ := NonGaussian.Bridge.Occupation.law (freeGraph (Length.in_band β.property).1.le Λ) a b
    let V := around z (L*2^i)
    Mesh.unit (XY.freeState β) (2^i) * (∫ h in touches (around z (2^i)), Equator.Window.Bridge.Transit.weight (clock f) U t h ∂μ) ≤
      K * marked μ (clock f) (U \ V) V t


variable {L : ℕ}

theorem protected_of_projection (ht : Current.BoundedTwist)
    (hL : 10 ≤ L) (p : Projects L) : ∃ K : ℝ, 0 < K ∧ Protected L K := by
  obtain ⟨K,hK,hit⟩ := Hit.time_hit ht
  refine ⟨4*K,by positivity,?_⟩
  intro β i hi Λ U z f hf hv a b ha hb t hn μ V
  let W := around z (10*2^i)
  let A := around z (2^i)
  have hw : W ⊆ V := by
    intro x hx
    rw [around_mem]
    exact (around_mem.mp hx).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hL))
  have he : ∀ x ∈ W, (f x).val = x := fun x hx => hf x (hv (hw hx))
  have hp : 0 < Mesh.unit (XY.freeState β) (2^i) :=
    mul_pos (by positivity) (Length.Ratio.amplitude_pos (Length.in_band β.property).1 _)
  let C := K / Mesh.unit (XY.freeState β) (2^i)
  have hc : 0 ≤ C := div_nonneg hK.le hp.le
  have h : (∫ h in touches A, Equator.Window.Bridge.Transit.weight (clock f) (U \ V) t h ∂μ) ≤
      4*C * marked μ (clock f) (U \ V) W t := by
    refine weighted_comparison p β i z a b f A W _ (fun x hx => hf x (mem_sdiff.mp hx).1)
      sdiff_disjoint hn hc ?_
    intro q hq hu ho
    refine raw_comparison β hq hu _ _ _ _ _ (fun x hx => ho (f x) (by rwa [he x hx])) hc ?_
    rw [show C = K / Mesh.unit (XY.freeState β) (2^i) from rfl,div_mul_eq_mul_div,le_div_iff₀ hp]
    exact hit β i hi q z hq hu ho f he a b (fun h => ha (hw h)) (fun h => hb (hw h))
  have hu : (∫ h in touches A, Equator.Window.Bridge.Transit.weight (clock f) U t h ∂μ) ≤
      (∫ h in touches A, Equator.Window.Bridge.Transit.weight (clock f) (U \ V) t h ∂μ) :=
    integral_mono (Equator.Window.Bridge.Transit.weight_integrable _ _ _ hn) (Equator.Window.Bridge.Transit.weight_integrable _ _ _ hn)
      (fun h => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (Mesh.spent_mono _ _ sdiff_subset) hn)))
  have hm : marked μ (clock f) (U \ V) W t ≤ marked μ (clock f) (U \ V) V t :=
    integral_mono (marked_integrable _ _ _ _ hn) (marked_integrable _ _ _ _ hn)
      (fun h => mul_le_mul_of_nonneg_right (Mesh.spent_mono _ _ hw) (Equator.Window.Bridge.Transit.weight_pos ..).le)
  refine (mul_le_mul_of_nonneg_left (hu.trans h) hp.le).trans ?_
  rw [← mul_assoc,mul_left_comm _ 4,show C = K / Mesh.unit (XY.freeState β) (2^i) from rfl,
    mul_div_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_left hm (by positivity)


theorem protected_of_twist (ht : Current.BoundedTwist) :
    ∃ L : ℕ, 10 ≤ L ∧ ∃ K : ℝ, 0 < K ∧ Protected L K := by
  obtain ⟨L,hL,h⟩ := projects ht
  exact ⟨L,hL,protected_of_projection ht hL h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection
