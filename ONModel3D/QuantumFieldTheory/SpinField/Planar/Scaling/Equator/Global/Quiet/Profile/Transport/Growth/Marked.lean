module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restoration beyond the large aperture wins from the independently
smaller magnetic hole, even after multiplication by the whole outer volume. -/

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
theorem far (a : Record ν B κ) (s : Scales) (t : ℕ → ℝ) :
    Pay s.deep (-(4*s.e)) (fun i =>
      a.budget s i*B*farFee (s.window i) (remoteFee (a.engine s i (t i) (Y i) (V i) (U i))
        a.Λ (a.budget s i) a.fee (s.magnetic i) (s.hole i))) := by
  have hv := ((s.magnetic_rate.rpow (3/2)).pay.left a.g.cost).left (a.Λ.D+1)
  have hh := ((a.budget_rate s).left (priceFactor a.Λ a.fee)).mul
    (s.hole_rate.rpow (-(49/16))).pay
  have hx := ((s.window_rate.pay.pow 3).left (27*9^3)).mul
    ((s.window_rate.pay.left 4).mul (hv.mul hh))
  refine (((a.budget_rate s).right B).mul hx).weaken s.large ?_
  norm_num
  linarith only [s.first,s.second,s.w_pos]

omit ht in
theorem remaining (t : ℕ → ℝ) (hC : 0 < C) (ha : Pay s.deep 0 α) :
    Pay s.deep (-(4*s.e)) (fun i =>
      remainderCost (a.engine s i (t i) (Y i) (V i) (U i)) a.Λ (α i) (a.budget s i)
        a.fee (s.hole i) (s.magnetic i) (C*s.hole i) a.exchange) :=
  (((scalar_ring h hC ha).add (point_ring a s hC)).add (unit_ring a s hC)).add
    (far Y V U a s t)

theorem marked (hC : 0 < C) (ha : Pay s.deep 0 α) :
    ∀ᶠ i in atTop, markedCost (a.engine s i (T i) (Y i) (V i) (U i)) a.Λ
      (α i) (a.budget s i) a.fee (s.hole i) (s.magnetic i) (C*s.hole i) a.exchange
      (a.scalar s i) a.L a.polar ≤ 1/s.size i := by
  have he := (model_price h ht Y V U).add ((remaining h Y V U T hC ha).left 2)
  exact s.endgame (he.weaken s.large (by linarith only [s.positive]))

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
