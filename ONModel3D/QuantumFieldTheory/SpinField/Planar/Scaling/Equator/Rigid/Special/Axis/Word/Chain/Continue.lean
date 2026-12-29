module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Continuation.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact subdomains of the Wick path turn the pointwise Euclidean
limit of the bounded words into convergence at the physical endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Filter Complex Metric Set QFTInfra.Foundation
open Projection.Entire.Energy.Insertion
open scoped Topology

theorem path_tendsto {k : ℕ} {X : Config 2 k} {ε R : ℝ} (he : 0 < ε)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) (Ordered.domain X ε))
    (hg : DifferentiableOn ℂ g (Ordered.domain X ε))
    (hb : ∀ n z, z ∈ Ordered.domain X ε → ‖f n z‖ ≤ R)
    (hl : ∀ t : ℝ, (t:ℂ) ∈ Ordered.domain X ε →
      Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => f n (-I)) atTop (𝓝 (g (-I))) := by
  let U := Ordered.domain X (ε/2) ∩ ball (0:ℂ) 2
  have ho : IsOpen U := (Ordered.domain_open _ _).inter isOpen_ball
  have hc : Convex ℝ U := (Ordered.domain_convex _ _).inter (convex_ball _ _)
  have h₀ : 0 ∈ U := ⟨Ordered.domain_zero X (half_pos he),mem_ball_self (by norm_num)⟩
  have hz : -I ∈ U := ⟨Ordered.domain_end X (half_pos he),by simp⟩
  have hu : closure U ⊆ Ordered.domain X ε := by
    intro z hz i
    have hd : IsClosed {w : ℂ | |w.re * X i 0| ≤ ε/2/4} :=
      isClosed_le (continuous_re.mul continuous_const).abs continuous_const
    have hp : |z.re * X i 0| ≤ ε/2/4 :=
      closure_minimal (s := U) (fun _ hw => (hw.1 i).le) hd hz
    linarith only [hp,he]
  have hk := (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset
    isClosed_closure (closure_minimal (inter_subset_right.trans ball_subset_closedBall)
      isClosed_closedBall : closure U ⊆ _)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hg.continuousOn.mono hu)
  have hs : U ⊆ Ordered.domain X ε := subset_closure.trans hu
  let B := |R|+|C|+1
  have hB : 0 < B := by unfold B; positivity
  have hd (n : ℕ) (z : ℂ) (h : z ∈ U) : ‖f n z - g z‖ ≤ B := by
    refine (norm_sub_le _ _).trans ?_
    unfold B
    linarith only [hb n z (hs h),hC z (subset_closure h),le_abs_self R,le_abs_self C]
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨m,t,a,ht,hw⟩ := Continuation.approximate ho hc.isPreconnected h₀ hz
    (div_pos (half_pos hδ) hB)
  have hsum : Tendsto (fun n => ∑ i, a i * (f n (t i) - g (t i))) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero,Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ =>
        ((hl (t i) (hs (ht i))).sub_const (g (t i))).const_mul (a i))
  filter_upwards [hsum.eventually (ball_mem_nhds _ (half_pos hδ))] with n hn
  have h₁ := hw (fun z => f n z - g z) B hB (((hf n).sub hg).mono hs) (hd n)
  rw [div_mul_cancel₀ _ hB.ne'] at h₁
  rw [dist_zero_right] at hn
  rw [dist_eq_norm_sub]
  exact (norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add_of_le_of_lt h₁ hn).trans_eq (add_halves δ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
