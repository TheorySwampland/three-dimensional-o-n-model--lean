module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Expense
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translate the exponential remainder of the short layers into a relative error in the actual density. -/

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

variable {A : Type} {m n N L k : ℕ} {D U : Finset Site}
    {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}
open Update (Layers)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
variable {H : Layers A} {r : ℕ} {a d T : ℝ}
open PowerSeries WordJet WordJet.Refine
open Marginal (energySeries energy_zero energy_succ weight_one)
open Marginal.Correction (stack reciprocal project_inverse weight_bound)
variable {G : ℕ → Layers A}
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (hq : ∀ S x, 0 < entries q S x)

def remainder (k N : ℕ) (M : ℝ) := (k+1:ℝ)*(8*(1+(N:ℝ))^4*M)

theorem remainder_pos (hM : 0 < M) (k N : ℕ) : 0 < remainder k N M := by
  unfold remainder
  positivity

theorem series_tail (hh : Homogeneous q) (hr : 0 < r) (hd : 0 < d)
    (hM : 0 < M) (hH : ∀ i < k, Decays q r d M (G i)) (n N : ℕ) :
    BoundedJet (table q hq (box N)) k r (remainder k N M*exp (-(d/32*n)))
      (fun x => energySeries (limited n G) N x - energySeries G N x) := by
  rw [remainder,mul_assoc]
  refine stack hr (by positivity) ?_
  intro i hi
  cases i with
  | zero =>
    simp only [map_sub,coeff_zero_eq_constantCoeff_apply,energy_zero,sub_zero]
    exact Moment.uniform _ _ (by positivity) (fun _ => by rw [abs_zero]; positivity)
  | succ i =>
    simp only [map_sub,energy_succ,limited]
    exact (tail hq hh hr hd (hH i hi) n N).dom fun x => (abs_sub_comm ..).le

theorem truncate (hh : Homogeneous q) (hr : 0 < r) (hd : 0 < d) (hM : 0 < M)
    (hH : ∀ i < k, Decays q ((k+1)*(2*(2*r))) d M (G i))
    (hW : BoundedJet (table q hq (box N)) k (2*r) B (Marginal.weight G N)) (h : n ≤ N) :
    BoundedJet (table q hq (box N)) k r
      (B * Marginal.Correction.loss k (remainder k N M * exp (-(d/32*n))))
      (fun x => Marginal.weight G N x - half G h x * Shield.tilt (outer G h x)) := by
  have h₀ (x : Word A N) :
      constantCoeff (energySeries (limited n G) N x - energySeries G N x) = 0 := by
    rw [map_sub,energy_zero,energy_zero,sub_zero]
  have he := series_tail hq hh (by positivity) hd hM hH n N
  have ht := Marginal.Correction.relative (by omega : 0 < 2*r)
    (mul_pos (remainder_pos hM _ _) (Real.exp_pos _)) h₀ he
  refine Moment.dom (hW.product ht) fun x => le_of_eq (congrArg abs (congrArg (testNorm k 1) ?_))
  dsimp only
  rw [← factor,mul_sub,mul_one]
  unfold Marginal.weight
  rw [← Shield.tilt_add (energy_zero ..) (h₀ x),add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
