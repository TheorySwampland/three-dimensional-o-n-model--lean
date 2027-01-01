module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar first moment can afford the Hölder loss of the large hole.
Its disconnected product is estimated by volume alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

open Critical NonGaussian MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Insertion (expense Pricing)
variable {ν : State} {B : ℝ} {s : Scales} {c : Costs ν} {κ : Primitive.Control}
    {σ : ℝ} {D N : ℕ → ℝ}

open Insertion (Frame)
open Frame (Shell)
open Selection.Observation.Estimate.Discrete (Raw)
variable {Λ : Shell ν B κ} {Y : ℕ → Observable} {V : ℕ → Fin 3 → Observable}
    {U : ℕ → Raw} {J L A H C : ℝ}

namespace Record

variable {a : Record ν B κ} (h : Reserve s a.c κ a.p a.Λ.σ)
    (ht : ∀ᶠ i in atTop, 16*s.b*s.deep i ≤ T i)
    (Y : ℕ → Observable) (V : ℕ → Fin 3 → Observable) (U : ℕ → Raw)
include h ht

variable {α : ℕ → ℝ}

omit h ht in
theorem ball (s : Scales) (hC : 0 < C) (hf : Pay s.deep x f) :
    Pay s.deep (-3*s.q+(-s.q+x))
      (fun i => ballFee (C*s.hole i) (f i)) := by
  have hr := ((s.hole_rate.left hC).pay.left 4)
  have he := ((hr.pow 3).left (27*9^3)).mul (hr.mul hf)
  refine he.weaken s.large ?_
  norm_num

omit ht in
theorem scalar_ring (hC : 0 < C) (ha : Pay s.deep 0 α) :
    Pay s.deep (-(4*s.e)) (fun i => scalarRingFee a.Λ (α i) (a.budget s i) a.fee
      (s.hole i) (C*s.hole i) a.exchange) := by
  have hk := (a.budget_rate s).mul (s.hole_rate.rpow (-a.Λ.σ)).pay
  have hs := (((hk.pow 2).left a.exchange).mul (ha.pow 2)).mul
    (((s.hole_rate.left hC).left (by norm_num : (0:ℝ)<4)).rpow a.Λ.η).pay
  have h₁ := hk.left (priceFactor a.Λ a.fee)
  have hp := h₁.mul (ball s hC h₁)
  refine (hs.weaken s.large ?_).add (hp.weaken s.large ?_)
  · norm_num
    linarith only [s.positive,h.shrink,mul_le_mul_of_nonneg_right a.Λ.reserve s.q_pos.le]
  linarith only [s.positive,s.target,mul_le_mul_of_nonneg_right
    (shell_exp a.Λ).2 s.q_pos.le]

omit h ht in
theorem point_ring (a : Record ν B κ) (s : Scales) (hC : 0 < C) :
    Pay s.deep (-(4*s.e)) (fun i =>
      a.budget s i*B*radialFee (C*s.hole i) (jointFee a.Λ (a.budget s i) a.fee)) := by
  have hh := (a.budget_rate s).left (priceFactor a.Λ a.fee)
  have hv := hh.left ((a.Λ.D+1)*(a.Λ.P.magnetic*Shell.δ^(-(3/4:ℝ))))
  have ha := (((hv.left 2).left Count.volumeCost).right (Insertion.dyadicCost (1/8))).mul
    (((s.hole_rate.left hC).left (by norm_num : (0:ℝ)<4)).rpow (1/8)).pay
  exact (((a.budget_rate s).right B).mul ha).weaken s.large (by
    linarith only [s.positive,s.target])

omit h ht in
theorem unit_ring (a : Record ν B κ) (s : Scales) (hC : 0 < C) :
    Pay s.deep (-(4*s.e)) (fun i => priceFactor a.Λ a.fee*a.budget s i *
      ballFee (C*s.hole i) (priceFactor a.Λ a.fee*a.budget s i)) := by
  have hh := (a.budget_rate s).left (priceFactor a.Λ a.fee)
  exact (hh.mul (ball s hC hh)).weaken s.large (by linarith only [s.positive,s.target])

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
