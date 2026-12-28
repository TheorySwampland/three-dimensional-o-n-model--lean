module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Iterate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Positivity

/-! A common geometric majorant at every positive target weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale

open Set MeasureTheory Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {A : Operator E T} {z : ∀ r, T r} {C R : ℝ}
    {u v : ℝ → E} {a r t : ℝ}

def limit (A : Operator E T) (z : ∀ r, T r) (u : ℝ → E) (a : ℝ) (r t : ℝ) : T r :=
  limUnder atTop fun n => iterate A z u a n r t

theorem target (hv : Travel v u) (hs : Small a C R) (hl : Travel.length u < a)
    (hr : r ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) : Window u (width a n) r t :=
  Window.full hr ht (hs.width_pos n) (hl.trans_le (hs.width_lower n))
    (amount_mono hv ht (right_mem_Icc.mpr zero_le_one))

namespace Reserve

variable [∀ r, CompleteSpace (T r)] (J : Reserve A z C R)
    (hv : Travel v u) (hs : Small a C R) (hl : Travel.length u < a)

include J hv hs hl

theorem geometric (hr : r ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (iterate A z u a n r t) (iterate A z u a (n+1) r t) ≤ R / 4 * (1 / 2 : ℝ) ^ n := by
  rw [dist_comm, dist_eq_norm, ← Small.radius_step]
  exact (target hv hs hl hr ht (n+1)).increment hs
    ((J.approx hv hs n).increment (target hv hs hl hr ht n))

theorem tendsto (hr : r ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => iterate A z u a n r t) atTop (𝓝 (limit A z u a r t)) :=
  (cauchySeq_of_le_geometric (1 / 2) (R / 4) (by norm_num)
    (J.geometric hv hs hl hr ht)).tendsto_limUnder

theorem uniform (hr : r ∈ Ioc (0 : ℝ) 1) :
    TendstoUniformlyOn (fun n => iterate A z u a n r) (limit A z u a r) atTop (Icc 0 1) := by
  have hq : (1 : ℝ) / 2 < 1 := by norm_num
  have ht : Tendsto (fun n : ℕ => R / 4 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hq).const_mul (R / 4)).div_const
        (1 - 1 / 2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with n hn t ht'
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto (1 / 2) (R / 4) hq
    (J.geometric hv hs hl hr ht') (J.tendsto hv hs hl hr ht') n).trans_lt hn

theorem continuous (hr : r ∈ Ioc (0 : ℝ) 1) :
    ContinuousOn (limit A z u a r) (Icc 0 1) :=
  (J.uniform hv hs hl hr).continuousOn
    (Eventually.of_forall (fun n => (J.approx hv hs n).piece.continuous
      (target hv hs hl hr (right_mem_Icc.mpr zero_le_one) n))).frequently

theorem close (hr : r ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    limit A z u a r t ∈ closedBall (z r) R :=
  isClosed_closedBall.mem_of_tendsto (J.tendsto hv hs hl hr ht)
    (Eventually.of_forall fun n => (J.approx hv hs n).piece.close (target hv hs hl hr ht n))

theorem start (hr : r ∈ Ioc (0 : ℝ) 1) : limit A z u a r 0 = z r := by
  apply tendsto_nhds_unique (J.tendsto hv hs hl hr (left_mem_Icc.mpr zero_le_one))
  refine tendsto_const_nhds.congr fun n => ?_
  cases n <;> simp [iterate, step]

end Reserve
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale
end
