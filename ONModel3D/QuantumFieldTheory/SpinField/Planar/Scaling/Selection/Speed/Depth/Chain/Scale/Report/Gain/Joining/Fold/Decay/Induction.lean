module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Path
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At each degree telescope the ordinary propagation of the current
coefficient. Its forcing is controlled by one lower degree on the full
interval, including all possible insertion times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference
open Meet.Reading (positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)
open Reverse (Test along along_succ along_lift normAt normAt_nonneg normAt_mono normAt_sub)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M t i j k r n : ℕ} {K : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    {a b c B C D U : ℝ}

open NonGaussian
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ} {L₀ : ℕ}

open PowerSeries WordJet WordJet.Refine WordJet.Shield
open Meet.Taylor (table)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment attach)
open Marginal.Correction (stack reciprocal)
variable {d e s : ℕ} {F : Word A M → Direction} {p : Letters A}
  {hp : ∀ S x, 0 < entries p S x}

open Recovery.Layer.Band.Tree (combine le_combine extract)
variable [Nonempty A] (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
  (hq : ∀ j, Lower (q j) κ)
  {W : Word A (combine M m) → Direction} {G : ℕ → Word A M → Direction}
  {mode : Bool} {J : ℕ}

variable {V : ℕ → Word A (combine M m) → Direction}

variable {hc hκ hq}

namespace Path

variable (h : Path hc hκ hq V G k r n mode C c a U D)
include h

theorem force (hd : d ≤ k) (hi : i ≤ d) (hj : j < n)
    (ih : ∀ e < d, ∀ j ≤ n, BoundedJet (law hκ hq j M) e (level k r e)
      (D*budget k M C c U^(e+1)*exp (-(a*j))) (rest hκ hq j mode (G j))) :
    normAt (q (j+1)) (2*level k r d)
      (layer (G (j+1)) i - Reverse.predict hc hκ hq M j (layer (G j) i)) ≤
        fee k U*(D*budget k M C c U^d)*exp (-(a*j)) := by
  rw [← plain_layer,← coeff_sub]
  have hr := h.order
  have hh : 0 < level k r d := lt_of_lt_of_le (by omega : 0 < r) (level_low ..)
  cases d with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hi,h.step _ hj,step_zero hc hκ hq (h.unit j hj)]
    have hp : 0 ≤ fee k U := fee_nonneg _ h.high
    have he := h.scale
    exact Reverse.normAt_bound _ _ (by rw [pow_zero,mul_one]; positivity) (by
      intro y
      rw [Pi.zero_apply,abs_zero,pow_zero,mul_one]
      positivity)
  | succ d =>
    have he := h.error_bound hd hj (ih d (Nat.lt_succ_self _) j hj.le)
    exact (coeff_norm (by positivity) he hi).trans_eq (by ring)

theorem induction_bound (hd : d ≤ k) :
    ∀ t ≤ n, BoundedJet (law hκ hq t M) d (level k r d)
      (D*budget k M C c U^(d+1)*exp (-(a*t))) (rest hκ hq t mode (G t)) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro t ht
    have hr := h.order
    have hh : 0 < level k r d := lt_of_lt_of_le (by omega : 0 < r) (level_low ..)
    have hp : 0 ≤ fee k U := fee_nonneg _ h.high
    have hu := h.scale
    have hv := zero_lt_one.trans_le h.cost
    have he := zero_lt_one.trans_le (budget_pos k M h.cost c h.high)
    refine BoundedJet.mono (combine_slices hh ?_ ?_) (price hd (ht.trans h.size)
      h.cost h.speed h.high h.scale)
    · positivity
    intro i hi
    rw [rest,endpoint_layer]
    exact (h.segment t ht d hd).sum (X := fun j => layer (G j) i) hh
      (positive (hq t) hκ) (by positivity) (h.input hd hi)
      (fun j hj => h.force hd hi (hj.trans_le ht)
        (fun e he => ih e he (he.le.trans hd)))

theorem bound (ht : t ≤ n) :
    BoundedJet (law hκ hq t M) k r (D*budget k M C c U^(k+1)*exp (-(a*t)))
      (rest hκ hq t mode (G t)) := by
  simpa only [level,tsub_self,pow_zero,one_mul] using h.induction_bound le_rfl t ht

end Path

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
