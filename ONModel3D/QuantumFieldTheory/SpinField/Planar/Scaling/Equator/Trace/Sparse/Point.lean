module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Budget
import Mathlib.Tactic.Ring

/-! # The scalar heat test using only single tensor entries -/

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

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem column_size (T : Stencil) (R d k : ℕ) :
    size ν k (divergence (column T R d)) ≤ size ν k (divergence (weighted T R d)) := by
  rw [column,ray_eq,divergence_smul,along_divergence,weighted,divergence_smul,
    size_smul,size_smul,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (along_le hν (entry_ready T).local_divergence R k)
    (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans (le_of_eq (by ring))

theorem weighted_bound (T : Stencil) (R : ℕ) (hd : 0 < d)
    {U : Column} (hu : Ready U) (he : divergence (weighted T R d) = divergence U) :
    (T.mirror ν R).trace.square (index d + 1) ≤ 108 * expense ν d U := by
  have hc := column_size hν T R d (2 * gap d)
  rw [he] at hc
  rw [square_column hν T R hd]
  exact (pow_le_pow_left₀ (mul_nonneg (by positivity) (size_nonneg ..))
    (mul_le_mul_of_nonneg_left hc (by positivity)) 2).trans (divergence_sq hν hu _)

variable {T : ℕ → Stencil} {R : ℕ → ℕ} {e : Experiment ν}

def field (T : ℕ → Stencil) (R : ℕ → ℕ) (d : ℕ) : Column :=
  weighted (T (index d)) (R (index d)) d

omit hν in
theorem field_ready (T : ℕ → Stencil) (R : ℕ → ℕ) (d : ℕ) :
    Ready (field T R d) := weighted_ready _ _ _

theorem heat_zero (he : e.mirror = mirrors T R ν) {W : ℕ → Column}
    (hw : ∀ d, 0 < d → Ready (W d))
    (ha : ∀ d, 0 < d → divergence (field T R d) = divergence (W d))
    (hs : ∀ i, Tendsto (fun d => slope ν d i (W d i)) atTop (𝓝 0)) :
    Tendsto (fun d => ((e.trial hν).band (index d)).heat) atTop (𝓝 0) := by
  have hg : Tendsto (fun d => 108 * expense ν d (W d)) atTop (𝓝 0) := by
    simpa only [expense,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ => (hs i).pow 2)).const_mul (108:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards with d
    rw [Experiment.heat]
    exact (e.mirror _).trace.nonneg hν _
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [Experiment.heat,he]
  exact weighted_bound hν _ _ hd (hw d hd) (ha d hd)

theorem sparse_of_heat (e : Experiment ν)
    (h : Tendsto (fun d => ((e.trial hν).band (index d)).heat) atTop (𝓝 0)) :
    (e.trial hν).Sparse := by
  intro ε hε
  refine ⟨{index 1},?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (h.eventually_lt_const hε)] with n hn
  exact ⟨index 1,Finset.mem_singleton_self _,by rw [index_multiple _ (by decide),one_mul]; exact hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
