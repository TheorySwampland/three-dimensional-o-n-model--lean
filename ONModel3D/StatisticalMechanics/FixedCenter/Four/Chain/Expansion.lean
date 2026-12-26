module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Character
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Fixed

/-! Exact sum over terminal arrows. Both series include all possible
arrow counts, with zero weight outside the conserved sectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

open XY.Current (sector direction)
open Five.Angular (rate)

variable [Fintype E] (u v : E → V) (k : Side E → ℝ) (c : Step E m → ℝ) (t : E → ℝ)

theorem sector_join (n : Flow (Side E)) (r : Flow (Step E m)) :
    sector (direction (χ u v)) (rate (strength k c) (bias t)) 1 (join E m (n,r)) =
      base u v k t n *
      (if Arrow.net r = copy n then XY.Current.weight (XY.Current.rate c) r else 0) := by
  rw [sector, one_mul, weight_join, base, Five.Angular.atom, sector, one_mul, Merge.character_net]
  simp only [monomial_join_eq]
  split_ifs with h g l <;> simp_all

theorem hasSum_join (n : Flow (Side E)) :
    HasSum (fun r : Flow (Step E m) =>
      sector (direction (χ u v)) (rate (strength k c) (bias t)) 1 (join E m (n,r)))
      (weight u v k c t n) := by
  exact ((hasSum_fixed c (copy n)).mul_left (base u v k t n)).congr_fun
    fun r => sector_join u v k c t n r

variable [Fintype V]

theorem hasSum_weight : HasSum (weight u v k c t) (Z u v k c t) := by
  have h := (join E m).hasSum_iff.mpr (hasSum_table (χ u v) (strength k c) (bias t))
  exact h.prod_fiberwise (hasSum_join u v k c t)

omit [Fintype V] in
theorem weight_div (n : Flow (Side E)) :
    weight u v k c t n / divisor c = normal u v k c t n := by
  rw [weight, divisor, normal, prod_div_distrib, mul_div_assoc]

theorem hasSum_normal : HasSum (normal u v k c t) (partition u v k c t) :=
  ((hasSum_weight u v k c t).div_const (divisor c)).congr_fun fun n => (weight_div u v k c t n).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
