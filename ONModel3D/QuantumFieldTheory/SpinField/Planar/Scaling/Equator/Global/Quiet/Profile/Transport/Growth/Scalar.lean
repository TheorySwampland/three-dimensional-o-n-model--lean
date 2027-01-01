module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Boundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The source cutoff differentiated in the numerator gains one quarter
power of the large aperture. The polar inner flux is cheaper still. -/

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

omit h ht in
theorem edge (a : Record ν B κ) (s : Scales) :
    Pay s.deep (-(s.q/8)) (fun i => edgeCost a.g.price a.A (a.scalar s i) (s.hole i)) := by
  have h₁ := (s.hole_rate.pay.left (160*a.A)).left 3
  have h₂ := ((a.scalar_rate s).div
    ((s.hole_rate.div_const (by norm_num : (0:ℝ)<2)).pow 3)).left a.g.price.A
  have h₃ := ((s.hole_rate.left (by norm_num : (0:ℝ)<8)).rpow (9/4)).pay.right a.g.price.C
  refine (h₁.mul (h₂.mul h₃)).weaken s.large ?_
  norm_num
  linarith only [s.positive,s.target]

omit ht in
theorem polar_rate :
    Pay s.deep (-s.q) (fun i =>
      a.g.price.A*(a.polar*a.L*a.scalar s i*(s.gate i)^(4*κ.δ)*
        (s.hole i/64)^(-(2+4*κ.δ)))) := by
  have he := (s.hole_rate.div_const (by norm_num : (0:ℝ)<64)).rpow (-(2+4*κ.δ))
  have hv := (s.gate_rate.rpow (4*κ.δ)).pay
  have hh := ((((a.scalar_rate s).left (a.polar*a.L)).mul hv).mul he.pay).left a.g.price.A
  exact hh.weaken s.large (by linarith only [s.positive,s.target,h.polar])

theorem scalar_price :
    Pay s.deep (-(s.q/8)) (fun i => (a.engine s i (T i) (Y i) (V i) (U i)).scalarFee
      κ (s.hole i) (a.scalar s i) a.L a.polar) := by
  have he := (scalar_mark h ht Y V U).add (polar_rate h)
  exact (edge a s).add (he.weaken s.large (by linarith only [s.q_pos]))

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
