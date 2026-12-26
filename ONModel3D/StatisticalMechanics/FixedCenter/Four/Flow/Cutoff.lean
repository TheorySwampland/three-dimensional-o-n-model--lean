module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Drift
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Bound
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! A smooth cutoff in the maximum norm. The pressure and backward field
agree on a neighborhood of the closed observation box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Filter Metric
open scoped Topology ContDiff

variable {N : ℕ+} {V E : Type} [Fintype E] {x : Space E}

def cutoff (E : Type) [Fintype E] : ContDiffBump (0 : Space E) :=
  ⟨3/16,1/4,by norm_num,by norm_num⟩

theorem Small.eq_one (hx : Small x) :
    ⇑(cutoff E) =ᶠ[𝓝 x] 1 := by
  have hm : ‖x‖ ≤ 1/8 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)).mpr hx
  apply ContDiffBump.eventuallyEq_one_of_mem_ball
  rw [mem_ball, dist_zero_right]
  exact hm.trans_lt (by norm_num [cutoff])

theorem cutoff_zero (hx : 1/4 ≤ ‖x‖) : cutoff E x = 0 :=
  (cutoff E).zero_of_le_dist (by rw [dist_zero_right]; exact hx)

theorem cutoff_vanishes (hx : 1/4 < ‖x‖) :
    ⇑(cutoff E) =ᶠ[𝓝 x] 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact cutoff_zero hy.le

variable [Fintype V] [DecidableEq V] [DecidableEq E] (G : Graph N V E)
    (t : E → ℝ) (q : Base N V E)

def cutPressure : Ito.Scalar (Index E) := fun s x => cutoff E x * pressure G t q s x

def cutField : Ito.Vector (Index E) := fun s x i => cutoff E x * backward G t q s x i

def error (b : ℝ) (n : ℕ) :=
  Ito.error (cutPressure G t q) (cutField G t q) b n

theorem support (s : ℝ) (hx : 1/4 ≤ ‖x‖) :
    cutPressure G t q s x = 0 ∧ cutField G t q s x = 0 := by
  constructor
  · simp only [cutPressure,cutoff_zero hx,zero_mul]
  ext
  simp only [cutField,cutoff_zero hx,zero_mul,Pi.zero_apply]

omit [DecidableEq V] [DecidableEq E] in
theorem pressure_germ (s : ℝ) (hx : Small x) :
    cutPressure G t q s =ᶠ[𝓝 x] pressure G t q s := by
  filter_upwards [hx.eq_one] with y hy
  rw [cutPressure, hy, Pi.one_apply, one_mul]

theorem field_germ (s : ℝ) (hx : Small x) (j : Index E) :
    Ito.component (cutField G t q) j s =ᶠ[𝓝 x] Ito.component (backward G t q) j s := by
  filter_upwards [hx.eq_one] with y hy
  simp only [Ito.component, cutField, hy, Pi.one_apply, one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
