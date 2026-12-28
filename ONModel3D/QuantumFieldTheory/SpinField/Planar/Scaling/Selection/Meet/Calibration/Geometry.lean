module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Leg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform separation geometry and the common depth. A fixed fraction
of the odd gap produces an exponential gain simultaneously on all legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open Marker MeasureTheory

variable {J : ℕ} {r α β Δ σ ℓ K L : ℝ}

/-- r is the mesh divided by the separation. -/
def Band (J : ℕ) (r α β : ℝ) : Prop :=
  exp (-β * J) ≤ r ∧ r ≤ exp (-α * J)

theorem band {b R : ℝ} (hb : 1 < b) (hl : exp (-(log b / 3) * J) ≤ R)
    (hu : R ≤ exp J) : Band J ((b^J)⁻¹/R) (2*log b/3) (log b + 1) := by
  have hp := (exp_pos _).trans_le hl
  have hd : (b^J)⁻¹ = exp (-log b * J) := by
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_natCast_mul,
      Real.exp_log (zero_lt_one.trans hb)]
  rw [hd]
  constructor
  · rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; exact congrArg Real.exp (by ring))
  · rw [div_le_iff₀ hp]
    exact le_trans (le_of_eq (by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)))
      (mul_le_mul_of_nonneg_left hl (exp_pos _).le)

theorem Band.power (h : Band J r α β) (hs : 0 ≤ σ) : r ^ σ ≤ exp (-(α*σ)*J) := by
  have hp := (exp_pos _).le.trans h.1
  exact (Real.rpow_le_rpow hp h.2 hs).trans_eq
    (by rw [← Real.exp_mul]; exact congrArg Real.exp (by ring))

theorem Band.leading (h : Band J r α β) (hb : 0 ≤ β)
    (hd : 0 ≤ 2*Δ) (hu : 2*Δ ≤ 3) (hl : 0 < ℓ) (hj : 2 ≤ ℓ * exp J) :
    2 ≤ ℓ*r^Δ * exp ((1+2*β)*J) := by
  have h₁ : exp (-β * J) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (Nat.cast_nonneg _))
  have h₂ : exp (-β*J) ^ (2:ℝ) ≤ r ^ Δ :=
    (Real.rpow_le_rpow_of_exponent_ge (exp_pos _) h₁
      (by linarith only [hu] : Δ ≤ 2)).trans
        (Real.rpow_le_rpow (exp_pos _).le h.1 (by linarith only [hd]))
  rw [mul_assoc]
  refine hj.trans (mul_le_mul_of_nonneg_left ?_ hl.le)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
  rw [← Real.exp_mul, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

/-- Conditions on the common depth, independent of the number of legs.
The same leading coefficient works for both colors. -/
structure Width (J : ℕ) (α β σ ℓ K L : ℝ) : Prop where
  speed : 0 < α
  upper : 0 ≤ β
  gap : 0 < σ
  norm : 0 ≤ K
  displacement : 0 ≤ L
  first : 2 ≤ ℓ * exp J
  small : pairCost K L * exp (-(α*σ)*J) ≤ 1/2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f q : Ω → ℝ} {u : ℝ}

theorem Width.relative (h : Width J α β σ ℓ K L) (hr : Band J r α β) :
    pairCost K L * r ^ σ ≤ 1/2 := by
  have hl := h.displacement
  exact (mul_le_mul_of_nonneg_left (hr.power h.gap.le) (by
    unfold pairCost; positivity)).trans h.small

theorem Leg.inverse (h : Leg μ f q u r ℓ Δ σ K L)
    (hw : Width J α β σ ℓ K L) (hr : Band J r α β) :
    (√u)⁻¹ ≤ exp ((1+2*β)*J) := by
  obtain ⟨_,_,hp,_,_⟩ := h.center
  exact (h.pair.ratio (hw.relative hr)).exponential
    (hr.leading hw.upper h.pair.dimension h.pair.upper hp.leading hw.first)

theorem Leg.precision (h : Leg μ f q u r ℓ Δ σ K L)
    (hw : Width J α β σ ℓ K L) (hr : Band J r α β) :
    Second μ ((√u)⁻¹ • f - q) (legCost K L * exp (-(α*σ)*J)) := by
  have hc := legCost_nonneg hw.norm hw.displacement
  have hp := (exp_pos _).le.trans hr.1
  exact enlarge (h.error (hw.relative hr)) (mul_nonneg hc (Real.rpow_nonneg hp _))
    (mul_le_mul_of_nonneg_left (hr.power hw.gap.le) hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
