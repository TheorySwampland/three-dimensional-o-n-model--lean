module

public import ONModel3D.StatisticalMechanics.Directional.Mass

/-! The actual observable alphabet and its conditional probabilities.
The label includes the direction and the cell, without a flag for the
uniform error branch. See ising-ii/random.md, lines 60–91. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {δ β ε : ℝ}

namespace Cover

variable (C : Cover N δ)

abbrev Letter := Dir N × ↥C.points

def good (z : C.Letter) : Set (Spin N) := {x | 0 < C.q (dir z.1) z.2 x}

theorem open_good (z : C.Letter) : IsOpen (C.good z) :=
  isOpen_lt continuous_const (C.continuous _ _)

theorem near_good {z : C.Letter} {x : Spin N} (h : x ∈ C.good z) :
    ‖foot (dir z.1) x - foot (dir z.1) z.2.val‖ ≤ δ :=
  C.near _ _ _ h

def report (ε : ℝ) (x : Spin N) (z : C.Letter) :=
  freq z.1 * ((1-ε) * C.q (dir z.1) z.2 x + ε / Fintype.card ↥C.points)

theorem report_continuous (ε : ℝ) (z : C.Letter) : Continuous (fun x => C.report ε x z) :=
  continuous_const.mul ((continuous_const.mul (C.continuous _ _)).add continuous_const)

theorem report_lower (he : ε ≤ 1) (x : Spin N) (z : C.Letter) :
    freq z.1 * (ε/Fintype.card ↥C.points) ≤ C.report ε x z :=
  mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr he) (C.nonneg _ _ _))) (freq_pos _).le

theorem report_pos (he : 0 < ε) (he1 : ε < 1) (x : Spin N) (z : C.Letter) :
    0 < C.report ε x z :=
  (mul_pos (freq_pos _) (div_pos he C.card_pos)).trans_le (C.report_lower he1.le x z)

theorem sum_report_dir (ε : ℝ) (x : Spin N) (a : Dir N) :
    ∑ i : ↥C.points, C.report ε x (a,i) = freq a := by
  simp only [report,← Finset.mul_sum,Finset.sum_add_distrib,C.sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [mul_div_cancel₀ _ C.card_pos.ne', sub_add_cancel, mul_one]

theorem sum_report (ε : ℝ) (x : Spin N) : ∑ z, C.report ε x z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [C.sum_report_dir, sum_freq]

theorem dir_marginal (ε : ℝ) (x : Spin N) (f : Dir N → ℝ) :
    ∑ z : C.Letter, C.report ε x z * f z.1 = ∑ a, freq a * f a := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_mul,C.sum_report_dir]

theorem wrong_le (he : 0 < ε) (x : Spin N)
    [DecidablePred (fun z : C.Letter => x ∈ C.good z)] :
    (∑ z : C.Letter, C.report ε x z * (if x ∈ C.good z then 0 else 1)) ≤ ε := by
  calc
    _ ≤ ∑ z : C.Letter, freq z.1 * (ε / Fintype.card ↥C.points) := by
      refine Finset.sum_le_sum fun z _ => ?_
      split
      · rw [mul_zero]
        exact (mul_pos (freq_pos _) (div_pos he C.card_pos)).le
      · rename_i h
        have hz : C.q (dir z.1) z.2 x = 0 := le_antisymm (not_lt.mp h) (C.nonneg _ _ _)
        simp only [report,hz,mul_zero,zero_add,mul_one,le_refl]
    _ = ε := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp_rw [mul_left_comm (Fintype.card ↥C.points:ℝ),mul_div_cancel₀ _ C.card_pos.ne']
      rw [← Finset.sum_mul,sum_freq,one_mul]

def alpha (β ε : ℝ) :=
  Real.exp (12*β)*ε / ((Fintype.card ↥C.points:ℝ)*(1-ε)*C.minMass)

theorem alpha_pos (β : ℝ) (he : 0 < ε) (he1 : ε < 1) : 0 < C.alpha β ε :=
  div_pos (mul_pos (Real.exp_pos _) he)
    (mul_pos (mul_pos C.card_pos (sub_pos.mpr he1)) C.minMass_pos)

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
