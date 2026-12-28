module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Approximation

/-! # Vanishing along all integer scales from finite local approximation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

open Stress.Fixed.Shell.Slide (ratioCost ratioCost_pos)

def units : ℕ := 4 * ratioCost

theorem units_pos : 0 < units := Nat.mul_pos (by decide) ratioCost_pos

def stride (n : ℕ) : ℕ := (n+1) / units

theorem stride_tendsto : Tendsto stride atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k*units)] with n hn
  exact (Nat.le_div_iff_mul_le units_pos).mpr (hn.trans (Nat.le_succ n))

theorem stride_lower (n : ℕ) : 4 * gap (stride n) ≤ n+1 := by
  rw [gap,← mul_assoc]
  exact Nat.mul_div_le _ _

theorem stride_upper (n : ℕ) (h : 0 < stride n) : n+1 ≤ (2 * units) * stride n := by
  have hu := Nat.mod_lt (n+1) units_pos
  have he : (n+1) % units + units * stride n = n+1 := Nat.mod_add_div _ _
  have hv : units ≤ units * stride n := Nat.le_mul_of_pos_right _ h
  rw [mul_assoc,two_mul]
  omega

variable {T : ℕ → Stencil} {R : ℕ → ℕ} {W : ℕ → Column} {e : Experiment ν}

theorem vanishing (hν : IsFreeBoundaryState betaChi ν)
    (hw : ∀ᶠ n in atTop, Ready (W n))
    (he : ∀ᶠ n in atTop, divergence (weighted (T n) (R n) (stride n)) = divergence (W n))
    (ha : ∀ i, Approximated ν stride (fun n => W n i)) :
    Tendsto (Mirror.reading (mirrors T R ν)) atTop (𝓝 0) := by
  have hs (i) := (ha i).slope_zero hν stride_tendsto (hw.mono fun _ h => h i) i
  have hg : Tendsto (fun n => 108 * expense ν (stride n) (W n)) atTop (𝓝 0) := by
    simpa only [expense,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ => (hs i).pow 2)).const_mul (108:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact .of_forall fun n => ((T n).mirror ν (R n)).trace.nonneg hν _
  filter_upwards [hw,he,stride_tendsto.eventually (eventually_gt_atTop 0)] with n h hn hd
  let X := ((T n).mirror ν (R n)).trace
  have hp : index (stride n) + 1 ≤ n+1 := (index_succ hd).trans_le (stride_lower n)
  exact (axis.pair_antitone (Threshold.reflected hν).1 X.finite X.above X.regular hp).trans
    (weighted_bound hν (T n) (R n) hd h hn)

theorem sparse_of_limit (hν : IsFreeBoundaryState betaChi ν)
    (h : Tendsto (Mirror.reading e.mirror) atTop (𝓝 0)) : (e.trial hν).Sparse := by
  intro ε hε
  refine ⟨{0},?_⟩
  filter_upwards [h.eventually_lt_const hε] with n hn
  refine ⟨0,Finset.mem_singleton_self _,?_⟩
  simpa only [Experiment.heat,multiple,zero_add,one_mul,Nat.add_sub_cancel] using hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
