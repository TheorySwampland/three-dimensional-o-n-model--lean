module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Permit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the precision required to replace the raw magnetic word
from the two terminal estimates. The outside forecast and the initial
radius are both paid for before choosing the final level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Filter Critical Network Real
open Relay Relay.Era.Middle
open Relay.Record (accuracy radiusCost)
open Exchange.Cost (Rate)
open scoped Classical

variable {κ : Type} [Fintype κ] {d : Fee κ} {k m j P B D : ℕ}
    {p : Rate k} {σ : ℝ}

structure Payment (d : Fee κ) (p : Rate k) (m j P B D : ℕ) (σ : ℝ) : Prop where
  price : Era.Middle.price d (exp (σ*j)) ≤ exp (2*j)
  first : ∀ r : Spacing, r.val ≤ B*(j:ℝ)^D →
    Era.Middle.first d (exp (σ*j)) σ j r ≤ exp (σ*j)*exp (4*σ*j)
  later : Era.Middle.later d (exp (σ*j)) σ j ≤ exp (σ*j)*exp (4*σ*j)
  long : exp (σ*j)*exp (4*σ*j) + exp (σ*j)*exp (4*σ*j) ≤ exp (8*σ*j)
  near : exp (σ*j) * Near.factor κ (exp (σ*j)+exp (σ*j)) 4 ≤ exp (8*σ*j)
  weak : ∀ o ≤ P, cost p o j * (exp (σ*j) * (6*exp (σ*j))) ≤ exp (-accuracy m σ*j)
  release : exp (radiusCost m*j) * (exp (σ*j) * (exp (-accuracy m σ*j) + exp (-accuracy m σ*j))) ≤
    exp (-1*j)

theorem payment (d : Fee κ) (hσ : 0 < σ) (h₀ : σ ≤ 1)
    (hp : demand P (radiusCost m) p.cap ≤ p.power) (B D : ℕ) :
    ∀ᶠ j : ℕ in atTop, Payment d p m j P B D σ := by
  filter_upwards [payable d,Era.Middle.initial hσ d B D,subsequent hσ d,growing κ hσ,
    weak_price hp h₀,Raw.error_rate (radiusCost m) σ 1 1] with j hv hi hl hg hw hr
  have hx : exp (σ*j) ≤ exp j := exp_le_exp.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) h₀)
  have he : 1 ≤ exp (σ*j) := one_le_exp_iff.mpr (mul_nonneg hσ.le (Nat.cast_nonneg _))
  refine ⟨hv _ hx,fun r h' => hi _ h' _ he,hl _ he,hg.1,hg.2,?_,?_⟩
  · intro o ho
    rw [show accuracy m σ = radiusCost m + σ + 2 by rw [accuracy,Raw.accuracy]; ring]
    exact hw o ho
  rw [one_mul] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
