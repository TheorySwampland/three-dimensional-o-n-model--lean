module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Select

/-! One fixed scale step from a raw moment to a higher prediction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

private theorem split_bound {a t c D u v : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hc : 0 < c) (hD : 0 < D) (hu : 0 ≤ u)
    (h₀ : v^128 ≤ c * u^128) (h₁ : D*t ≤ u → v^128 ≤ a^128*u^128) :
    v ≤ ((1+c)*D)*t + a*u := by
  rcases le_total (D*t) u with h | h
  · have hh : v ≤ a*u := le_of_pow_le_pow_left₀ (by decide : 128 ≠ 0)
      (by positivity) ((h₁ h).trans_eq (mul_pow _ _ _).symm)
    exact hh.trans (le_add_of_nonneg_left (by positivity))
  have h₂ : c ≤ (1+c)^128 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith only [hc]) (by decide))
  have hh : v ≤ (1+c)*u := by
    apply le_of_pow_le_pow_left₀ (by decide : 128 ≠ 0) (by positivity)
    rw [mul_pow]
    exact h₀.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [mul_assoc (1+c) D]
  exact (hh.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))

theorem bound {η : ℝ} (hη : 0 < η) :
    ∃ b K : ℕ, ∃ M : ℝ, 2 ≤ b ∧ 16 ≤ K ∧ 0 < M ∧
      ∀ β ν, Row β ν → ∀ r : ℕ, b ≤ r → ∀ X : Observable, Continuous X →
      DependsOn X (box r : Set Site) → ∀ H : ℝ, 0 ≤ H → normMoment β r 128 X ≤ H^128 →
        high β 128 X (K*r) ≤ M * normMoment β r 1 X + (η * (K:ℝ)^(-(95/32:ℝ))) * H := by
  obtain ⟨b,F,B,C,hb,_,_,hC,he⟩ := budget (k := 127) (by decide) (513*380+1)
  obtain ⟨K,d,δ,hK,hd,hδ,hs,hn,hg⟩ := select (B := B) hη F
  have hc := count_pos d
  refine ⟨b,K,(1+C)*count d^(3*127:ℕ),hb,hK,by positivity,?_⟩
  intro β ν hν r hr X hX hdX H hH hm
  obtain ⟨h₀,h₁⟩ := he β ν hν d r (K*r) hd hr (hg r).1 X hX hdX H hH hm
  refine split_bound (by positivity) (normMoment_nonneg ..) hC (by positivity)
    hH h₀ fun hu => ?_
  exact (h₁ δ hδ hn (hg r).2 hu).trans (mul_le_mul_of_nonneg_right hs (pow_nonneg hH _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
