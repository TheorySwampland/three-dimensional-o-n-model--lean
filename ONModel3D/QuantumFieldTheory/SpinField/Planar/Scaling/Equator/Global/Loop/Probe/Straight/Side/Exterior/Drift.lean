module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bit.Bound
public import UniqueCFT.Entropy.StateDeficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The change in the absolute mixing error from reading one more digit is bounded by its local rotation cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open UniqueCFT.Entropy renaming Pattern → Row, weight → bitMass
open Plane (Bit block data)
open Plane.Bit (Pair value mass index)

namespace Exterior

variable {μ : ProbabilityMeasure (Bit → Bool)} {s t u : Finset Bit} {i : Bit} {d : ℝ}

def drift (μ : ProbabilityMeasure (Bit → Bool)) (x : Row s) (t : Finset Bit) :=
  ∑ z : Row t, |jointWeight μ x z - bitMass μ x * bitMass μ z|

private theorem marginal (μ : ProbabilityMeasure (Bit → Bool)) (i : Bit) (z : Row t) :
    mass μ i false z + mass μ i true z = bitMass μ z := by
  have hm := sum_jointWeight_left μ {i} z
  rw [← Equiv.sum_comp (index i).symm, Fin.sum_univ_two] at hm
  exact hm

private theorem one_side {x y : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : x ≤ exp (2*d)*y) : x - y ≤ 2*d*(x+y) := by
  have hs : (1-2*d)*x ≤ y := by
    refine (mul_le_mul_of_nonneg_right (show 1-2*d ≤ exp (-(2*d)) by
      linarith only [add_one_le_exp (-(2*d))]) hx).trans ?_
    rwa [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  linarith only [hs,mul_nonneg hd hy]

private theorem imbalance (h : Pair μ i d) (hd : 0 ≤ d) (hi : i ∉ t) (z : Row t) :
    |mass μ i false z - mass μ i true z| ≤ 2*d*bitMass μ z := by
  rw [← marginal μ i z]
  refine abs_sub_le_iff.mpr ⟨one_side hd measureReal_nonneg measureReal_nonneg
    (h _ hi z).1, ?_⟩
  rw [add_comm]
  exact one_side hd measureReal_nonneg measureReal_nonneg (h _ hi z).2

private theorem scalar {x y a c p : ℝ} (hp : 0 ≤ p) :
    |x-p*a| + |y-p*c| ≤ |x+y-p*(a+c)| + |x-y| + p*|a-c| := by
  have hu := abs_add_le (x+y-p*(a+c)) (x-y-p*(a-c))
  have hv := abs_sub (x+y-p*(a+c)) (x-y-p*(a-c))
  have hw := abs_sub (x-y) (p*(a-c))
  rw [abs_mul, abs_of_nonneg hp] at hw
  rw [show x+y-p*(a+c)+(x-y-p*(a-c)) = 2*(x-p*a) by ring,
    abs_mul, abs_of_pos zero_lt_two] at hu
  rw [show x+y-p*(a+c)-(x-y-p*(a-c)) = 2*(y-p*c) by ring,
    abs_mul, abs_of_pos zero_lt_two] at hv
  linarith only [hu, hv, hw]

private theorem branch (h : Pair μ i d) (hd : 0 ≤ d) (hi : i ∉ s ∪ t)
    (hst : Disjoint s t) (hit : Disjoint {i} t) (hu : {i} ∪ t = u)
    (x : Row s) (z : Row t) :
    (∑ y : Row {i}, |jointWeight μ x ((split hit hu).symm (y,z)) -
      bitMass μ x * bitMass μ ((split hit hu).symm (y,z))|) ≤
      |jointWeight μ x z - bitMass μ x * bitMass μ z| +
      2*d*jointWeight μ x z + bitMass μ x * (2*d*bitMass μ z) := by
  let q := (split hst rfl).symm (x,z)
  have he (a : Bool) : jointWeight μ x ((split hit hu).symm (value i a,z)) = mass μ i a q := by
    unfold q
    rw [jointWeight, cylinder_split_symm, mass, cylinder_split_symm,
      Set.inter_left_comm]
  have hm (a : Bool) : bitMass μ ((split hit hu).symm (value i a,z)) = mass μ i a z :=
    weight_join μ hit hu _ z
  have hw : bitMass μ q = jointWeight μ x z := weight_join μ hst rfl x z
  rw [← Equiv.sum_comp (index i).symm, Fin.sum_univ_two]
  change |jointWeight μ x ((split hit hu).symm (value i false,z)) -
    bitMass μ x * bitMass μ ((split hit hu).symm (value i false,z))| +
    |jointWeight μ x ((split hit hu).symm (value i true,z)) -
    bitMass μ x * bitMass μ ((split hit hu).symm (value i true,z))| ≤ _
  rw [he, he, hm, hm, ← hw]
  refine (scalar (UniqueCFT.Entropy.weight_nonneg μ x)).trans ?_
  rw [marginal, marginal]
  exact add_le_add (add_le_add le_rfl (imbalance h hd hi q))
    (mul_le_mul_of_nonneg_left (imbalance h hd (Finset.disjoint_singleton_left.mp hit) z)
      (UniqueCFT.Entropy.weight_nonneg μ x))

theorem drift_insert (h : Pair μ i d) (hd : 0 ≤ d) (hi : i ∉ s ∪ t)
    (hst : Disjoint s t) (x : Row s) :
    drift μ x (insert i t) ≤ drift μ x t + 4*d := by
  have hit : Disjoint {i} t :=
    Finset.disjoint_singleton_left.mpr fun h => hi (Finset.mem_union_right _ h)
  have hu : {i} ∪ t = insert i t := Finset.singleton_union i t
  rw [drift, ← Equiv.sum_comp (split hit hu).symm, Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_le_sum fun z _ => branch h hd hi hst hit hu x z).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_jointWeight, sum_weight, mul_one, drift]
  have hx : bitMass μ x ≤ 1 := (Finset.single_le_sum (f := bitMass μ)
    (fun y _ => UniqueCFT.Entropy.weight_nonneg μ y) (Finset.mem_univ x)).trans_eq (sum_weight μ s)
  linarith only [mul_le_mul_of_nonneg_left hx hd]

end Exterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
