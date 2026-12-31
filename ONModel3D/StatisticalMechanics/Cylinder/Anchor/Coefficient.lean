module

public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Chain
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Kernel
public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path.Coefficient
import Mathlib.Tactic

/-! Identifying the open chains with the even field coefficients.
In zero field a marked return reads the squared coordinate. In a field
the difference is exactly the diagonal conductance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor

open Function MeasureTheory FixedCenter.Large FixedCenter.Four.Pair Stiffness
open Depletion.Path (coefficient coefficient_succ coefficient_zero continuous_coefficient coefficient_sum)

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {h : ℝ}
    {f g : (V → ℝ) → ℝ}

theorem chain_partition (hs : ∀ i j, J i j = J j i) (h : ℝ) (k : ℕ) :
    chain J h k (Wick.partition J) = coefficient J (fun _ => h) (2*k) := by
  induction k with
  | zero => rw [chain,Nat.mul_zero,coefficient_zero]
  | succ k ih =>
    have hc : Continuous (coefficient J (fun _ => h) (2*k)) := continuous_coefficient _
    have hu (i : V) : Continuous fun x => h * coefficient J (fun _ => h) (2*k) x :=
      continuous_const.mul hc
    funext x
    rw [chain,ih,Nat.mul_succ,coefficient_succ hs]
    simp only [path_eq_sum hu,track_const_mul J _ _ h hc,← Finset.mul_sum]
    ring

theorem chain_sum (hs : ∀ i j, J i j = J j i) (h : ℝ) (x : V → ℝ) :
    HasSum (fun k => chain J h k (Wick.partition J) x) (Sign.mass J (fun _ => h) x) := by
  have hi : Injective (fun n : ℕ => 2*n) := by intro i j hij; dsimp at hij; omega
  have hz (n : ℕ) (hn : n ∉ Set.range (fun k : ℕ => 2*k)) :
      coefficient J (fun _ => h) n x = 0 := by
    have hn' : Odd n := by
      rcases Nat.even_or_odd n with he|ho
      · obtain ⟨i,hi⟩ := he
        exact False.elim (hn ⟨i,by dsimp; omega⟩)
      exact ho
    unfold coefficient
    exact Wick.average_odd (fun y => by
      simp only [Wick.linear,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,hn'.neg_pow,neg_div]) x
  simp only [chain_partition hs]
  exact (hi.hasSum_iff (f := fun n => coefficient J (fun _ => h) n x) hz).mpr
    (coefficient_sum _ _ _)

theorem trace_partition (hs : ∀ i j, J i j = J j i) (s : Finset V) :
    trace J s (Wick.partition J) = fun x => square s x * Wick.partition J x := by
  funext x
  rw [trace,square,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : track J i i (Wick.partition J) = Wick.pair J i i := by
    rw [track,Wick.pair_eq_path hs]
    congr 1
    funext k y
    simp only [Wick.source_apply,Mark.pin]
  rw [he]
  exact (div_eq_iff (Wick.partition_pos x).ne').mp (Wick.kernel_self _ _)

theorem smooth_partition : ContDiff ℝ 1 (Wick.partition J) := by
  have he : Wick.partition J = Mark.mass J (fun _ => 0) := by
    rw [Mark.mass_eq_average]
    rw [Wick.partition]
    congr 1
    funext x
    simp [Mark.pull]
  rw [he]
  exact Mark.contDiff_mass

theorem trace_mass (hs : ∀ i j, J i j = J j i) (s : Finset V) (c x : V → ℝ) :
    trace J s (Sign.mass J c) x =
      (square s x - ∑ i ∈ s, Sign.M J c x i i) * Sign.mass J c x := by
  rw [trace,square,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := Sign.pair_split (c := c) hs x i i
  rw [Wick.kernel_self,Sign.extend] at he
  rw [Sign.mass_mark]
  refine (div_eq_iff (Mark.mass_pos x).ne').mp ?_
  rw [← sub_eq_iff_eq_add] at he
  rw [Mark.kernel_eq_path] at he
  exact he.symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor
end
