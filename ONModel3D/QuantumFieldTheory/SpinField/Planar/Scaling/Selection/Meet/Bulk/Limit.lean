module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Slice
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity

/-! Summability of the actual spatial increments supplies a common
limit and the same linear estimate for every pair of letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Reading Reading.Orbit Fisher Erase Finset Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} {q : Letters A} {b : ℕ} {K : Channel b A}
    (Q : Sample B q) (a d : A) (f : E) {m : ℕ} {κ : ℝ}

def factor (κ : ℝ) := 8 * (1 + (Real.sqrt κ)⁻¹)

theorem factor_nonneg (κ : ℝ) : 0 ≤ factor κ := by unfold factor; positivity

theorem uniform_norm (hp : Homogeneous q) (hk : K.push q = q)
    (hκ : 0 < κ) (hl : Floor K κ) (hm : 3 ≤ m)
    (hw : Q.LayerNorm cubes (Orbit.weight m)) (n : ℕ) :
    ‖trunc Q a d f n‖ ≤ factor κ * ‖f‖ := by
  have hc := factor_nonneg κ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.finite f (n+1)) hc)
  induction n with
  | zero =>
    rw [trunc_zero,norm_zero,sum_range_one]
    exact mul_nonneg hc (hw.nonneg f 0)
  | succ n ih =>
    rw [sum_range_succ,mul_add,add_comm (factor κ * _)]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add
      (increment Q a d f hp hk hκ hl hm n) ih)

theorem cauchy (hp : Homogeneous q) (hk : K.push q = q)
    (hκ : 0 < κ) (hl : Floor K κ) (hm : 3 ≤ m)
    (hw : Q.LayerNorm cubes (Orbit.weight m)) : CauchySeq (trunc Q a d f) := by
  have hs := (summable_nat_add_iff 1).mpr (hw.sum f).summable
  refine cauchySeq_of_dist_le_of_summable _ ?_ (hs.mul_left (factor κ))
  intro n
  rw [dist_comm,dist_eq_norm]
  exact increment Q a d f hp hk hκ hl hm n

theorem trunc_add (g : E) (n : ℕ) :
    trunc Q a d (f+g) n = trunc Q a d f n + trunc Q a d g n := by
  have he : localRead Q (f+g) n - localRead Q g n = localRead Q f n := by
    ext x
    simp only [localRead,Pi.sub_apply,map_add,add_sub_cancel_right]
  apply sub_eq_iff_eq_add.mp
  rw [trunc,trunc,trunc,← vector_diff,he]

theorem trunc_smul (r : ℝ) (n : ℕ) :
    trunc Q a d (r • f) n = r • trunc Q a d f n := by
  unfold trunc vector Tests.expand
  rw [smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_smul]
  unfold finiteRoot root
  rw [mul_sum]
  refine congrArg (· • _) (sum_congr rfl fun i _ => ?_)
  simp only [change,term,localRead,map_smul,smul_eq_mul,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
