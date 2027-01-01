module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compare two conditional fractions without using any lower bound on a perturbed probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m n N L k : ℕ} {D U : Finset Site}
    {P : Sensor A 0 L} {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}
open PowerSeries WordJet WordJet.Refine
open Marginal.Correction (stack reciprocal inverse)
variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
variable {r d : ℕ} {f W : Word A n → Direction}

theorem difference (u v a b : Direction) (ha : constantCoeff a = 1)
    (hb : constantCoeff b = 1) :
    u*a⁻¹ - v*b⁻¹ = ((u-v)*b - v*(a-b))*(a⁻¹*b⁻¹) := by
  calc
    _ = u*a⁻¹*(b*b⁻¹) - v*b⁻¹*(a*a⁻¹) := by
      rw [PowerSeries.mul_inv_cancel _ (by rw [hb]; exact one_ne_zero),
        PowerSeries.mul_inv_cancel _ (by rw [ha]; exact one_ne_zero),mul_one,mul_one]
    _ = _ := by ring

theorem quotient {X : Type} [Fintype X] {p : Law X} {u v a b : X → Direction} {H G : ℝ}
    (hr : 0 < r) (ha : ∀ x, constantCoeff (a x) = 1) (hb : ∀ x, constantCoeff (b x) = 1)
    (hd : BoundedJet p k (2*(2*r)) H (fun x => u x - v x))
    (he : BoundedJet p k (2*(2*r)) G (fun x => a x - b x))
    (hv : BoundedJet p k (2*(2*r)) (M*M) v) (hw : BoundedJet p k (2*(2*r)) M b)
    (hl : BoundedJet p k ((k+1)*(2*(2*r))) M a)
    (hm : BoundedJet p k ((k+1)*(2*(2*r))) M b) :
    BoundedJet p k r ((H*M+(M*M)*G)*(reciprocal k M*reciprocal k M))
      (fun x => u x*(a x)⁻¹ - v x*(b x)⁻¹) := by
  simp_rw [show ∀ x, u x*(a x)⁻¹ - v x*(b x)⁻¹ = ((u x-v x)*b x - v x*(a x-b x))*((a x)⁻¹*(b x)⁻¹) from
    fun x => difference _ _ _ _ (ha x) (hb x)]
  exact ((hd.product hw).minus (hv.product he) (by omega)).product
    ((inverse (by omega) ha hl).product (inverse (by omega) hb hm))

def input (k r : ℕ) := (k+1)*(16*r)

theorem lower {X : Type} [Fintype X] {p : Law X} {v : X → Direction}
    (h : BoundedJet p k (input k r) M v) (hM : 1 ≤ M)
    (hd : 0 < d) (hd' : d ≤ input k r) : BoundedJet p k d (2*M) v :=
  Moment.lower h (zero_lt_one.trans_le hM) hd hd'

theorem fit (k r : ℕ) : 16*r ≤ input k r :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
