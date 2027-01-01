module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The collision payment is proportional to the magnetic aperture. The
separated contribution may also spend the whole volume of the test class. -/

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

open Rigid.Special.Final.Single (Points)

omit h ht in
theorem variation (s : Scales) (B H : ℝ) :
    Pay s.deep (3*s.e) (fun i => variationCost B (s.size i) H (s.size i)) := by
  have hp := s.size_rate.pay
  have h₁ := hp.mul ((hp.pow 2).left 160)
  have h₂ := ((hp.left 2).left H).right B
  refine (h₁.weaken s.large ?_).add (h₂.weaken s.large ?_)
  · norm_num
    linarith only
  linarith only [s.positive]

omit h ht in
theorem near (s : Scales) (B H K : ℝ) :
    Pay s.deep s.e (fun i => neighbourhood B (s.size i) H K) :=
  ((s.size_rate.pay.right (160*((10:ℝ)^8)^2)).add (s.fixed_rate (H*(2*10^8)*B))).add
    (s.fixed_rate (B*(160*K)))

omit h ht in
theorem magnetic (a : Record ν B κ) (s : Scales) :
    Pay s.deep (-s.w) (fun i => pointCost a.g (s.magnetic i) (s.size i) a.H a.A a.Z) := by
  have he := (near s B a.H a.A).mul s.magnetic_rate.pay
  have h₁ := ((he.left 2).right (Points.pairCost a.g.price a.g.C a.Z)).right nearMass
  have hh := ((s.magnetic_rate.rpow (3/2)).pay.left a.g.cost).left (a.Z+1)
  have hv := (s.magnetic_rate.rpow (-(3/4))).pay.left a.g.cost
  have h₂ := ((variation s B a.H).mul (hh.mul hv)).mul ((s.size_rate.pay.left 2).pow 3)
  refine (h₁.weaken s.large ?_).add (h₂.weaken s.large ?_)
  · linarith only [s.first,s.second,s.w_pos]
  norm_num
  linarith only [s.first,s.second,s.w_pos]

theorem point_price :
    Pay s.deep (-s.q) (fun i => (a.engine s i (T i) (Y i) (V i) (U i)).pointFee
      (s.magnetic i) a.L) := by
  have he := ((s.gate_rate.rpow (1/4)).pay.left (a.c.second a.L*a.c.B)).left a.g.price.A
  exact ((magnetic a s).weaken s.large (neg_le_neg s.second)).add
    ((point_mark h ht Y V U).add (he.weaken s.large (by linarith only [s.second,s.w_pos])))

theorem model_price :
    Pay s.deep (-(4*s.e)) (fun i => (a.engine s i (T i) (Y i) (V i) (U i)).modelCost κ
      (s.hole i) (s.magnetic i) (a.scalar s i) a.L a.polar (a.budget s i*B)
      (priceFactor a.Λ a.fee*a.budget s i)) := by
  have hp := ((a.budget_rate s).right B).mul (point_price h ht Y V U)
  have hd := ((a.budget_rate s).left (priceFactor a.Λ a.fee)).mul (denominator h ht Y V U)
  refine Pay.add (Pay.add ((scalar_price h ht Y V U).weaken s.large ?_)
    (hp.weaken s.large ?_)) (hd.weaken s.large ?_)
  all_goals linarith only [s.positive,s.target]

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
