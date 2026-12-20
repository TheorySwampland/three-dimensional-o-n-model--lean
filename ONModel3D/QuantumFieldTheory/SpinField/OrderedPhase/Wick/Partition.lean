module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A smooth partition of unity by the integer translates of a single
compactly supported test. On each unit ball only one fixed finite box of
the lattice contributes to the normalizing sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter QFTInfra.Foundation
open scoped Topology ContDiff
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

private def cutoff : ContDiffBump (0 : Point 2) := ⟨1,2,by norm_num,by norm_num⟩

private def total (x : Point 2) : ℝ := ∑' k : Site, cutoff (x - latticePoint 1 k)

private theorem cutoff_local_box (x : Point 2) :
    ∃ r : ℕ, ∀ y ∈ Metric.ball x 1, ∀ k ∉ box r, cutoff (y - latticePoint 1 k) = 0 := by
  obtain ⟨r,hr⟩ := exists_nat_ge (‖x‖ + 3)
  refine ⟨r,?_⟩
  intro y hy k hk
  rw [Metric.mem_ball,dist_eq_norm] at hy
  by_contra hn
  have hz : ‖latticePoint 1 k - y‖ < 2 := by
    rw [norm_sub_rev]
    exact lt_of_not_ge fun h => hn (cutoff.zero_of_le_dist (by rwa [dist_zero_right]))
  have hnorm : ‖latticePoint 1 k‖ ≤ (r : ℝ) := by
    linarith only [norm_le_norm_sub_add (latticePoint 1 k) y,
      norm_le_norm_sub_add y x,hr,hy,hz]
  apply hk
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := (norm_le_pi_norm (latticePoint 1 k) i).trans hnorm
  rw [latticePoint,one_mul,Real.norm_eq_abs,abs_le] at hi
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩

private theorem summable_cutoff (x : Point 2) :
    Summable (fun k : Site => cutoff (x - latticePoint 1 k)) := by
  obtain ⟨r,hr⟩ := cutoff_local_box x
  exact (hasSum_sum_of_ne_finset_zero (hr x (Metric.mem_ball_self zero_lt_one))).summable

private theorem contDiff_total : ContDiff ℝ ∞ total := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨r,hr⟩ := cutoff_local_box x
  have hc : ContDiff ℝ ∞ (fun y : Point 2 => ∑ k ∈ box r, cutoff (y - latticePoint 1 k)) :=
    ContDiff.sum fun _ _ => cutoff.contDiff.comp (contDiff_id.sub contDiff_const)
  apply hc.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  exact tsum_eq_sum (hr y hy)

private theorem one_le_total (x : Point 2) : 1 ≤ total x := by
  let z : Site := fun i => ⌊x i⌋
  have hz : cutoff (x - latticePoint 1 z) = 1 := by
    apply cutoff.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    change |x i - 1 * ((⌊x i⌋ : ℤ) : ℝ)| ≤ 1
    rw [one_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (Int.fract_lt_one _).le
  exact hz.symm.trans_le ((summable_cutoff x).le_tsum z (fun _ _ => cutoff.nonneg))

private theorem total_sub (x : Point 2) (k : Site) : total (x - latticePoint 1 k) = total x := by
  unfold total
  rw [← (Equiv.addLeft k).tsum_eq (fun j => cutoff (x - latticePoint 1 j))]
  apply tsum_congr
  intro j
  have hadd : latticePoint 1 (k+j) = latticePoint 1 k + latticePoint 1 j := by
    funext i
    simp [latticePoint]
  rw [show (Equiv.addLeft k) j = k + j from rfl,hadd,sub_add_eq_sub_sub]

theorem exists_partition_bump :
    ∃ ψ : Critical.RealTest, HasCompactSupport (⇑ψ) ∧
      (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, 2 < ‖x‖ → ψ x = 0) ∧
      ∀ x : Point 2, HasSum (fun k : Site => ψ (x - latticePoint 1 k)) 1 := by
  have hp (x : Point 2) : 0 < total x := zero_lt_one.trans_le (one_le_total x)
  have hc : HasCompactSupport ((⇑cutoff) / total) := by
    rw [div_eq_mul_inv]
    exact cutoff.hasCompactSupport.mul_right
  have hd : ContDiff ℝ ∞ ((⇑cutoff) / total) :=
    cutoff.contDiff.div contDiff_total (fun x => (hp x).ne')
  refine ⟨hc.toSchwartzMap hd,hc,?_,?_,?_⟩
  · intro x
    exact ⟨div_nonneg cutoff.nonneg (hp x).le,
      div_le_one_of_le₀ (cutoff.le_one.trans (one_le_total x)) (hp x).le⟩
  · intro x hx
    change cutoff x / total x = 0
    rw [cutoff.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le),zero_div]
  · intro x
    have h : HasSum (fun k : Site => cutoff (x - latticePoint 1 k) / total x)
        (total x / total x) := (summable_cutoff x).hasSum.div_const _
    rw [div_self (hp x).ne'] at h
    change HasSum (fun k : Site => cutoff (x - latticePoint 1 k) / total (x - latticePoint 1 k)) 1
    simpa only [total_sub] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
