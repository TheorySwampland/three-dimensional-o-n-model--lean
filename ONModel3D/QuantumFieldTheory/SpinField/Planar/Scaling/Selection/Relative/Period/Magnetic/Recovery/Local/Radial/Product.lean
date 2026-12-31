module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Bound
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring

/-! The radial feedback starts after the first passage, so a
single factor of the generating variable accompanies convolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


def delay (f g : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, f j * g (n-(j+1))

theorem delay_sum {f g : ℕ → ℝ} {t : ℝ}
    (hf : Summable (fun i => ‖term f t i‖))
    (hg : Summable (fun i => ‖term g t i‖)) :
    HasSum (term (delay f g) t) (t * (series f t * series g t)) := by
  have he := (hasSum_sum_range_mul_of_summable_norm hf hg).mul_left t
  have hh : HasSum (fun i => term (delay f g) t (i+1)) (t * (series f t * series g t)) := by
    refine he.congr_fun fun n => ?_
    simp only [term,delay,smul_eq_mul,mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [Nat.add_sub_add_right,pow_succ',show t^n = t^j * t^(n-j) from by
      rw [← pow_add,Nat.add_sub_of_le hj']]
    ring
  rw [← hasSum_nat_add_iff' 1]
  simpa only [Finset.sum_range_one,term,delay,Finset.range_zero,Finset.sum_empty,smul_zero,sub_zero]
    using hh

variable {ι : Type} [Fintype ι]

theorem forced_sum {w : ι → ℕ → ℝ} {c : ℕ → ℝ} {A : ι → ℕ → ℝ} {t : ℝ}
    (hc : Summable (fun n => ‖term c t n‖))
    (hA : ∀ j, Summable (fun n => ‖term (A j) t n‖))
    (hw : ∀ j, Summable (fun n => ‖term (w j) t n‖))
    (h : ∀ n, f n = c n + ∑ j, delay (A j) (w j) n) :
    series f t = series c t + t * ∑ j, series (A j) t * series (w j) t := by
  have ht := hc.of_norm.hasSum.add
    (hasSum_sum (s := Finset.univ) (fun j _ => delay_sum (hA j) (hw j)))
  rw [Finset.mul_sum]
  refine HasSum.tsum_eq (ht.congr_fun fun n => ?_)
  simp only [term,h,smul_add,Finset.smul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
