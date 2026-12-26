module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Expand
import Mathlib.Tactic

/-! The position of every retained difference stays within the required
diagonal distance. This includes reversed time in the second batch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory
open Diagonal (level hop)
open Cyclic (delta)

variable {N L : ℕ+}

theorem place_level (L : ℕ+) (rev q : Bool) (d x k : ℕ) (j : Fin (k+1)) (u : ℕ) :
    ∃ z : ℤ, |z| ≤ 4 * (k:ℤ) ∧
      level rev (place rev (origin L d q x) k j u) =
        (if q then ↑(L.val / 2 + 2*k) else 0) +
        (if rev then -↑(x*d) else ↑(x*d)) + (z : ZMod L.val) := by
  refine ⟨(if rev then 0 else 2 * ((k-j.val:ℕ) : ℤ)) - (if q then 2 * (k:ℤ) else 0),?_,?_⟩
  · rw [abs_le]
    split_ifs <;> omega
  cases rev <;> cases q <;> simp [place,origin,hop,level] <;> ring

theorem choose {I : Type} [Fintype I] (μ : Measure (Cube L → Spin N)) [IsFiniteMeasure μ]
    (i : Fin N) (k : ℕ) (x : I → Cube L) :
    ∃ (rev : Bool) (j : I → Fin (k+1)) (u : ∀ p, Fin (discard rev k (j p)+1)),
      Fintype.card I * k ≤ 2 * (∑ p, keep rev k (j p)) ∧
      |∫ σ, ∏ p, temporal i k (x p) σ ∂μ| ≤
        4^(Fintype.card I * k) *
          |∫ σ, ∏ p, delta rev (place rev (x p) k (j p) (u p).val)
            (keep rev k (j p)) i σ ∂μ| := by
  obtain ⟨j,hj⟩ := partial_expand μ i k x
  obtain ⟨rev,hr⟩ := choose_direction k j
  obtain ⟨u,hu⟩ := discard_expand μ i k x j rev
  refine ⟨rev,j,u,hr,?_⟩
  refine (hj.trans (mul_le_mul_of_nonneg_left hu (by positivity))).trans_eq ?_
  rw [← mul_assoc,← mul_pow,show (2:ℝ)*2 = 4 by norm_num]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
