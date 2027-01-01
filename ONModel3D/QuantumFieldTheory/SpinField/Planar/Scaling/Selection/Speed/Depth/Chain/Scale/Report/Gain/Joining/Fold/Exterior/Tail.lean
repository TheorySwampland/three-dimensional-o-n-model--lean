module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Cutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each translate above the short cutoff carries the same exponential remainder. -/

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
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (hq : ∀ S x, 0 < entries q S x)

theorem point_error (hr : 0 < r) (hd : 0 < d) (hH : Decays q r d M H) (j n : ℕ) :
    Moment (table q hq (box j)) r (M*exp (-(d/32*n)))
      (fun x => H j x - short (n/2) H j x) := by
  have hM := hH.nonneg
  by_cases he : j ≤ n/2/16
  · simp only [short,ite_eq_left he,sub_self]
    exact Moment.uniform _ _ (by positivity) (fun _ => by rw [abs_zero]; positivity)
  simp only [short,ite_eq_right he,Pi.zero_apply,sub_zero]
  refine ((Update.Ring.moment_iff hq hr _).mpr (layer_decay hH j)).mono
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hM)
  have ht : (n:ℝ) ≤ 32*(j:ℝ) := by exact_mod_cast (show n ≤ 32*j by omega)
  nlinarith only [ht,hd]

theorem count (N : ℕ) : ((box (3*N/4)).card : ℝ) ≤ (2*(1+(N:ℝ)))^3 := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  push_cast
  have he : ((3*N/4:ℕ):ℝ) ≤ N := Nat.cast_le.mpr (by omega)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [he]) _

theorem tail (hh : Homogeneous q) (hr : 0 < r) (hd : 0 < d)
    (hH : Decays q r d M H) (n N : ℕ) :
    Moment (table q hq (box N)) r (8*(1+(N:ℝ))^4*M*exp (-(d/32*n)))
      (fun x => energy H N x - energy (short (n/2) H) N x) := by
  have hM := hH.nonneg
  let S := ↥(range (N/16+1))
  let J := ↥(box (3*N/4))
  let F (j : S) (u : J) (x : Word A N) :=
    let w := crop (energy_support (Nat.lt_succ_iff.mp (mem_range.mp j.property)) u.property) x
    H j.val w - short (n/2) H j.val w
  have he (j : S) (_ : j ∈ univ) (u : J) (_ : u ∈ univ) :
      Moment (table q hq (box N)) r (M*exp (-(d/32*n))) (F j u) :=
    ((table_crop hq hh (energy_support (Nat.lt_succ_iff.mp (mem_range.mp j.property)) u.property)).moment
      _).mpr (point_error hq hr hd hH j.val n)
  have hu := Moment.sum (univ : Finset S)
    (F := fun j x => ∑ u, F j u x) hr
    (by positivity : 0 ≤ ((univ : Finset J).card:ℝ)*(M*exp (-(d/32*n))))
    (fun j hj => Moment.sum univ hr (by positivity) (he j hj))
  simp only [energy,← sum_sub_distrib]
  refine hu.mono ?_
  unfold S J
  rw [card_univ,card_univ,Fintype.card_coe,Fintype.card_coe,card_range]
  have hl : ((N/16+1:ℕ):ℝ) ≤ 1+(N:ℝ) := by exact_mod_cast (show N/16+1 ≤ 1+N by omega)
  exact (mul_le_mul hl (mul_le_mul_of_nonneg_right (count N) (by positivity : 0 ≤ M*exp (-(d/32*n))))
    (by positivity) (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
