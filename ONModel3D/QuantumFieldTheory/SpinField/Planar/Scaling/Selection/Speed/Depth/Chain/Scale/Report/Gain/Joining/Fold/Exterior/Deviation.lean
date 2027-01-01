module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Allowance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An extensive weight can be replaced by the same central half-box weight at any larger radius. -/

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

def penalty (k : ℕ) (a : ℝ) :=
  let W := cover k a
  let R := reciprocal k W
  W * Marginal.Correction.loss k (size k a) * (2+W*2*R)*R

set_option maxHeartbeats 850000 in
theorem deviation (hh : Homogeneous q) (hr : 0 < r) (hd : 0 < d) (hM : 1 ≤ M)
    (hH : ∀ i < k, Decays q (order k r) d M (G i)) (hz : (1+(N:ℝ))*M ≤ a)
    (h : n ≤ N) (hD : D ⊆ box (n/4)) (hB : 0 < B)
    {f : Word A N → Direction}
    (hf : BoundedJet (table q hq (box N)) k (input k r) B f) :
    BoundedJet (table q hq (box N)) k r (penalty k a*B*exp (-(d/32*n)))
      (fun x => conditional (table q hq (box N)).mass (read D) (Marginal.weight G N) f x -
        conditional (table q hq (box N)).mass (read D) (half G h) f x) := by
  have ht := fit k r
  have h₂ : (k+1)*(2*(2*(2*r))) ≤ input k r := Nat.mul_le_mul_left _ (by omega)
  have h₁ : (k+1)*(2*r) ≤ input k r := Nat.mul_le_mul_left _ (by omega)
  have hp : 1 ≤ a := (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) hM).trans hz
  have hu : ∀ x, constantCoeff (half G h x) = 1 := fun x => weight_one ..
  have hv := weight_one G N
  have hx := fun {m : ℕ} (ht' : 0 < m) (hm : m ≤ input k r) => budget hq hh hr hd hM hH hz ht' hm
  have hy := fun {m : ℕ} (ht' : 0 < m) (hm : m ≤ input k r) => half_bound hq hh hr hd hM hH hz h ht' hm
  have hi := project_inverse (read D) (by omega : 0 < 2*r) hv (hx (by positivity) h₁)
  have hj := project_inverse (read D) (by omega : 0 < 2*(2*(2*r))) hu (hy (by positivity) h₂)
  have hc := conditional_gross (read D) (hy (by omega) (by omega)) hj
    (Moment.lower hf hB (by omega) (by omega))
  have hs : (k+1)*(2*(2*(2*(2*r)))) ≤ order k r := Nat.mul_le_mul_left _ (by omega)
  have he := truncate hq hh (by omega : 0 < 2*(2*r)) hd (zero_lt_one.trans_le hM)
    (k := k) (G := G) (fun i hi => (hH i hi).mono hs le_rfl le_rfl) (hx (by omega) (by omega)) h
  have he' := he.mono (mul_le_mul_of_nonneg_left
    (adjust_loss (remainder_pos (zero_lt_one.trans_le hM) _ _).le
      (size_bounds k hM hz).2 (by positivity) _) (zero_le_one.trans (cover_one k hp)))
  have ht' := adjust_bound hr hu hv (b := read D) (Z := fun x => Shield.tilt (outer G h x))
    (fun x y hx => congrArg Shield.tilt (outer_known h hD G x y hx)) he'
    (Moment.lower hf hB (by omega) (by omega)) hc hi
  exact ht'.mono (le_of_eq (by unfold penalty; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
