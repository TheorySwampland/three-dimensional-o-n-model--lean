module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Coin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centered physical insertion is integrable on the actual sparse support by the moment bound at its center. The readout retains both mass factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base

open Filter Finset PowerSeries Reference WordJet
open Real (exp)
open scoped Classical Topology

variable {j K k i s h d n m : ℕ} {M D A₀ ε C₀ : ℝ}
open TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ}
    {L : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {S : Finset Site} {x y : X} {a : Fin 2 → A → ℝ} {u : List Signal.Mark}
open Relay.Truncate
open Survey (Index)
variable [MeasurableSpace A] {q : Letters A}
    (hp : Baseline U s (-(j:ℤ)))
    (hq : ∀ S v, Selection.Path.origin (U (-(j:ℤ)) S v s) = entries q S v)
    (hm : 2 ≤ M) (hr : Profile.rootCost k ≤ M)
    (ha : ∀ i z, |a i z| ≤ M)

open Chain.Scale.Report.Gain.Carrier
open Balance (crop_zero)

def readPower (k e : ℕ) := 1+2+markPower k e+(1+1)

variable [MeasurableSingletonClass A]
set_option maxHeartbeats 1800000

include hq ha hm hr in
theorem amount
    (h₀ : ∀ S v, 0 < entries q S v) (hh : Homogeneous q) (hk : (k:ℝ)+1 ≤ M)
    (h : ∀ i : Index u, let d := (u.get i).2.1
      (table hp (pairSites d) x).price (Kernel.reveal id) k 2 ≤ M^2 ∧
      Panel.RealLeg q a d M)
    (hs : (table hp (sites j u) x).price (Kernel.reveal id) k 2 ≤ M^2)
    {V : X → X → (↥(box (j^2)) → A) → Direction}
    (hv : Potential.Posterior.Envelope q k 2 M (V x y)) :
    testNorm k 1 (insertMarked a U s j u V x y) ≤ M^readPower k u.length := by
  have hM : 0 ≤ M := le_trans (by norm_num) hm
  have hz : StatisticalMechanics.move 0 (box (j^2)) ⊆ sites j u := by
    rw [Tier.move_zero]
    exact central j u
  have hc := from_envelope h₀ hh (base hp hq (sites j u) x) hz (by decide : 0 < 2) hv
  rw [crop_zero (central j u)] at hc
  have hu := center_cost hM hs hc (pow_nonneg hM _) (marked hp hq hm hr ha h)
  rw [Relay.insert_read hp]
  refine hu.trans ?_
  rw [readPower,pow_add M (1+2+markPower k u.length) (1+1),pow_add M (1+2) (markPower k u.length),
    pow_add M 1 2,pow_add M 1 1,
    pow_one]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (mul_nonneg hM hM))
      (pow_nonneg hM _))
    (mul_le_mul_of_nonneg_right hk hM) (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
