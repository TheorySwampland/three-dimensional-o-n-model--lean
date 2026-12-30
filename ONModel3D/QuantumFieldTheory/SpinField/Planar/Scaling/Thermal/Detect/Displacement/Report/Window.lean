module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sixth moment control of odd tests at all distances below a small part of
the correlation length, from a bounded estimate for one step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report
open Critical MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open Stress.Fixed.Construction.Displacement.Odd
open scoped Topology

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {r s : ℕ} {P : Parity} {A B q θ : ℝ}

/-- The bounded estimate at one radius, given the control at all pairs of
radii with a smaller difference. Its error is a small part of A. -/
def Reduces (q : ℝ) (P : Parity) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (k : ℕ) (U θ : ℝ), 0 < θ ∧ ∀ᶠ r : ℕ in atTop,
    ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν → (r:ℝ) * Thermal.m β ≤ θ →
    ∀ s : ℕ, k*r ≤ s → ∀ A : ℝ, U ≤ A →
      Odd.Earlier β ν A q r r s P → SupBound ν (η*A) q r s P

/-- Control at every distance up to a small part of the correlation length. -/
def Controlled (θ A q : ℝ) (P : Parity) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ∀ s : ℕ, r ≤ s → (s:ℝ) * Thermal.m β ≤ θ → Odd.Control β ν A q r s P

theorem controlled (ht : Current.BoundedTwist) (hq : 0 ≤ q) (hq' : q < 5/2)
    (hr : Reduces q P) : ∃ A θ : ℝ, 0 < A ∧ 0 < θ ∧ Controlled θ A q P := by
  obtain ⟨C,hC,hc⟩ := Odd.price_of_twist ht
  obtain ⟨d,hd⟩ := exists_small hC hq'
  have hp := count_pos d
  let η := 1 / (4 * count d^2)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨k,U,θ,hθ,hk⟩ := hr η hη
  obtain ⟨R,hR⟩ := eventually_atTop.mp hk
  obtain ⟨b,hb,hb',hh⟩ := threshold q d k
  let J := Real.sqrt (2*C) * (b:ℝ)^q
  let A := max U (J+1)
  have hJ : 0 ≤ J := by unfold J; positivity
  have hA : 0 < A := lt_of_lt_of_le (show 0 < J+1 by linarith) (le_max_right _ _)
  have hK : 4 * (η*A) * count d ^ 2 ≤ A := by
    apply le_of_eq
    unfold η
    field_simp
  refine ⟨A,θ,hA,hθ,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop 0] with r hRr hr β ν hν s hs hm
  have hm₀ : 0 ≤ Thermal.m β := m_nonneg (Length.in_band hν.band)
  refine Odd.induct_window (S := s) hν hA hq hC (hc β inferInstance) ?_ hd hb' hh hK
    ((show J ≤ J+1 by linarith).trans (le_max_right _ _)) hRr hr hs (Nat.sub_le _ _)
  intro t l hRt _ hts htl _ he
  refine hR t hRt β ν hν ?_ l ((Nat.mul_le_mul_right t hb).trans htl) A (le_max_left _ _) ?_
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hts) hm₀).trans hm
  intro u p hu hu' hup hl
  exact he u p (hRt.trans hu) hu' hup hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
