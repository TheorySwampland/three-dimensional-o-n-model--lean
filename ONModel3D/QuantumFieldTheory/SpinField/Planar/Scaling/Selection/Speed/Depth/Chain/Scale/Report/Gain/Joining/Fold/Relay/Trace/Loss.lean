module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Polynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorb the number of retained directions, the entrance volume and the finite rank of the inverse into an arbitrarily small exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Filter Real
open MeasureTheory Network
open Network.Flow.Mark (Book)
open TreeJet (Setting)
open Clock (Budget)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C₀ q : ℝ}
    {a : Arm.Rate} {u : Setting ν b D A₀ C₀ q a}
    {σ ε M B R : ℝ} {i j k l N : ℕ}

theorem two (h : 2 ≤ exp (ε*j)) {x y : ℝ} (hx : x ≤ exp (ε*j)*exp (ε*j))
    (hy : y ≤ exp (ε*j)*exp (ε*j)) : x+y ≤ exp (3*ε*j) := by
  refine (add_le_add hx hy).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

theorem count_bound (κ : Type) [Fintype κ] (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ i ≤ j, count κ i ((k+1:ℝ)*exp (ε*j)) ≤ exp (3*ε*j) := by
  let A := (Fintype.card κ:ℝ)*(Fintype.card κ*(5*(k+1:ℝ)))
  filter_upwards [Clock.polynomial hε A 1,Clock.large hε 2] with j hj he i hi
  rw [pow_one] at hj
  have hA : 0 ≤ A := by unfold A; positivity
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) hA
  have ho : 1 ≤ exp (ε*j) := one_le_exp_iff.mpr (by positivity)
  refine two he (one_le_mul_of_one_le_of_one_le ho ho) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hu.trans hj) (exp_pos _).le)
  exact le_of_eq (by unfold A; ring)

theorem cost_bound (d : Fee κ) (hσ : 0 < σ) (hε : σ ≤ ε) (L : ℝ) (k N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ i ≤ j, ∀ R : ℝ, 1 ≤ R → R ≤ L*(j:ℝ)^N →
      cost d R (6*exp (σ*j)) 1 i ((k+1:ℝ)*exp (ε*j)) ≤ exp (3*ε*j) := by
  let A := d.a.T*6+1
  let C := (Fintype.card κ:ℝ)*(d.cut 1 1*(k+1:ℝ))
  have ht := d.a.merge
  have he := hσ.trans_le hε
  have hA : 0 ≤ A := by unfold A; positivity
  have hC : 0 ≤ C := by
    have hm := d.u.first
    have hr := d.a.pos
    unfold C Fee.cut Fee.top
    positivity
  filter_upwards [Clock.polynomial he (A*L^3) (N*3),Clock.polynomial he C 1,Clock.large he 2]
    with j hj hc h₂ i hi R hr hu
  rw [pow_mul, mul_assoc,← mul_pow] at hj
  rw [pow_one] at hc
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hr) hu 3) hA
  have h₀ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) hC
  refine two h₂ ?_ ?_
  · have hz : d.top 1 (6*exp (σ*j)) 1 ≤ A*exp (ε*j) := by
      have hq := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α := ℝ) j))
      unfold Fee.top A
      linarith only [mul_le_mul_of_nonneg_left hq (zero_le_one.trans ht),h₂]
    refine (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ R^3)).trans ?_
    rw [← mul_assoc,mul_comm (R^3)]
    exact mul_le_mul_of_nonneg_right (h₁.trans hj) (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h₀.trans hc) (exp_pos _).le)
  exact le_of_eq (by unfold C; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
