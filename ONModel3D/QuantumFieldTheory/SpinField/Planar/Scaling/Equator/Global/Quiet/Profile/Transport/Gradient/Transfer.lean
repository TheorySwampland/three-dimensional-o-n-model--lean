module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Seed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the cost of removing the local source up to an arbitrary
admissible radius. The estimate keeps the signed observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Price (Paid)
open Frame (transferCost transferCost_pos)

variable {P : Pricing F.ν B} {d L U p : ℝ} {s : ℕ} {X : Observable}

def fee (A H p U C L : ℝ) := opening H U C + transferCost A H p * L

theorem Input.fee_pos (h : Input F P X s p U C L) : 0 < fee P.A P.C p U C L :=
  add_pos h.opening_pos (mul_pos (transferCost_pos P.wall.pos P.field.positive h.power.2) h.rate)

theorem Input.change (h : Input F P X s p U C L) (hu : U*F.ρ ≤ d) (hd : 8*d ≤ 1)
    (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z d) (F.site f)
      (F.mask (U*F.ρ) z f (shift z X) - F.mask d z f (shift z X))
      (transferCost P.A P.C p * L * d^(9/4-p)) := by
  have hd' := h.ready.positive.trans_le hu
  have hl := h.rate
  refine (h.ready.paid_change hu hd hf h.bounded h.localize z
    (Q := L * d^(-p)) h.power (by positivity) ?_).mono (le_of_eq ?_)
  · intro u hv
    have hu' := h.ready.positive.trans_le hv.1
    refine (h.price _ ⟨hv.1,by linarith only [hv.2,hd]⟩).trans_eq ?_
    rw [div_rpow hd'.le hu'.le,rpow_neg hu'.le,rpow_neg hd'.le]
    have he := rpow_pos_of_pos hd' p
    field_simp
  have he : d^(-p) * expense d = d^(9/4-p) := by
    rw [expense,← rpow_add hd',sub_eq_neg_add]
  rw [← he]
  ring

theorem Input.opened (h : Input F P X s p U C L) (hu : U*F.ρ ≤ d) (hd : 8*d ≤ 1)
    (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z d) (F.site f) (shift z X - F.mask d z f (shift z X))
      (fee P.A P.C p U C L * d^(9/4-p)) := by
  rw [fee,add_mul]
  exact (h.seed hu hf z).trans (h.change hu hd hf z)

theorem Input.full (h : Input F P X s p U C L) (hu : U*F.ρ ≤ d) (hd : 8*d ≤ 1)
    (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z d) (F.site f) (shift z X) ((fee P.A P.C p U C L + P.A * L) * d^(-p)) := by
  have hd' := h.ready.positive.trans_le hu
  have hs : d ≤ 1 := by linarith only [hd]
  have hp := h.ready.paid_terminal hu hd hf h.bounded h.localize z
  have hm := hp.mono (mul_le_mul_of_nonneg_left (h.price d ⟨hu,hs⟩) P.wall.pos.le)
  have ht : d^(9/4-p) ≤ d^(-p) :=
    rpow_le_rpow_of_exponent_ge hd' hs (by linarith only)
  have he := (h.opened hu hd hf z).mono (mul_le_mul_of_nonneg_left ht h.fee_pos.le)
  exact (he.apply hm).mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient
end
