module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Resample.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Marginal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! After averaging the remaining spins the cost of each prescribed
connection is still measured at the original finite-volume temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Band
open Rewire (probability)
open Classical

variable {β δ : ℝ}

namespace Resample

open Stress.Fixed.Gap.Arm.Band.Bridge
open Stress.Fixed.Construction.ContactGrid (aligned_exterior)

variable {r : Region} {l : Schedule}

theorem group (hβ : 0 ≤ β) (hle : β ≤ NonGaussian.betaChi) (hδ : 0 ≤ δ)
    (hc : Response β (A r) (S r) (T r) δ) (τ : BondState (D r))
    (hl : ∀ a ∈ l, a.2.1 ∈ cubeWall r.s ∧ a.2.2 ∈ cubeWall r.L) :
    (∑ b ∈ success τ l, probability β (XY.freeLaw β (D r)) (combine τ b)) ≤
      2 ^ count r.s r.L (recState τ) * (2*δ) ^ l.length *
        ∑ b ∈ trials r, probability β (XY.freeLaw β (D r)) (combine τ b) := by
  obtain ⟨d,hd,he⟩ := exists_cap hβ hle
  obtain ⟨C,hC,hω⟩ := Expansion.law hβ he (D r)
  have hh (E : Finset (Table r)) :
      (∑ b ∈ E, probability β (XY.freeLaw β (D r)) (combine τ b)) =
        C * ∫ u, weighted d τ E u ∂reference 2 (D r) := by
    unfold weighted
    rw [XY.freeLaw, aligned_exterior, integral_finsetSum _ (fun b _ =>
      (Expansion.continuous_joint _ _).integrable_of_hasCompactSupport (.of_compactSpace _)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hω _
  rw [hh, hh, mul_left_comm (_ * (2*δ) ^ l.length) C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [← he] at hc
  exact compare_integrals (A := A r) (interior r) (continuous_weighted _ _ _)
    (continuous_weighted _ _ _) _ (fun u => average_bound d τ u hc hd hδ hl)

theorem conditional (hβ : 0 ≤ β) (hle : β ≤ NonGaussian.betaChi) (hδ : 0 ≤ δ)
    (hc : Response β (A r) (S r) (T r) δ) (ρ : BondState (A r))
    (hl : ∀ a ∈ l, a.2.1 ∈ cubeWall r.s ∧ a.2.2 ∈ cubeWall r.L) :
    (∑ ω ∈ fiber r.s r.L ρ with Links ω l, probability β (XY.freeLaw β (D r)) ω) ≤
      2 ^ count r.s r.L ρ * (2*δ) ^ l.length *
        ∑ ω ∈ fiber r.s r.L ρ, probability β (XY.freeLaw β (D r)) ω := by
  rw [record_sum hβ, record_sum hβ, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  by_cases hτ : recState τ = ρ
  · simp only [Finset.mem_filter, local_mem, hτ, true_and, Finset.filter_true]
    rw [← hτ]
    exact group hβ hle hδ hc τ hl
  simp [local_mem, hτ]

end Resample

/-- The edge law is taken on the smaller window, with its spins supplied
by an arbitrary enclosing free volume. -/
theorem requests {s L : ℕ} {A D : Finset Site} (hs : 1 ≤ s) (hL : 64 * s ≤ L)
    (hb : A ⊆ box L) (ha : box L \ box (s - 1) ⊆ A) (hd : A ⊆ D)
    (hβ : 0 ≤ β) (hle : β ≤ NonGaussian.betaChi) (hδ : 0 ≤ δ)
    (hc : Response β A (A ∩ box (2*s)) (A \ box (L/2-1)) δ)
    (ρ : BondState A) (l : Schedule)
    (hl : ∀ a ∈ l, a.2.1 ∈ cubeWall s ∧ a.2.2 ∈ cubeWall L) :
    (∑ ω ∈ fiber s L ρ with Links ω l, probability β (XY.freeLaw β D) ω) ≤
      2 ^ count s L ρ * (2*δ) ^ l.length *
        ∑ ω ∈ fiber s L ρ, probability β (XY.freeLaw β D) ω :=
  Resample.conditional (r := ⟨s,L,A,D,hs,hL,hb,ha,hd⟩) hβ hle hδ hc ρ hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end
