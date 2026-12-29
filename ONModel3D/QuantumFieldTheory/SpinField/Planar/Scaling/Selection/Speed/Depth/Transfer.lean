module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Prefix
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! A prefix of vanishing total cost carries the magnetic limit of
its starting point to its terminal step and to real times within it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

private theorem prefix_bound {w f : ℕ → ℝ} {K : ℝ} {n m j : ℕ}
    (hw : ∀ k, 0 ≤ w k) (hK : 0 ≤ K) (hj : j ≤ Nat.dist n m)
    (hstep : ∀ k ≥ min n m, |f (k+1) - f k| ≤ K * w k) :
    |f (atStep n m j) - f n| ≤ K * amount w n m j := by
  let F (i : ℕ) := f (atStep n m i)
  let W (i : ℕ) := w (atStep n m i)
  have hstart : F 0 = f n := by simp [F,start]
  rw [← hstart, ← Real.dist_eq, dist_comm]
  change dist (F 0) (F j) ≤ K * amount w n m j
  by_cases hnm : n ≤ m
  · have hbound (i : ℕ) (hi : i < j) : dist (F i) (F (i+1)) ≤ K * W i := by
      have hs : atStep n m (i+1) = atStep n m i + 1 := by
        simp only [atStep,ite_eq_left hnm,Nat.add_assoc]
      change dist (f (atStep n m i)) (f (atStep n m (i+1))) ≤ _
      rw [hs,dist_comm,Real.dist_eq]
      exact hstep _ (lower (hi.le.trans hj))
    have h := dist_le_range_sum_of_dist_le (f := F) j (fun {i} => hbound i)
    rw [← Finset.mul_sum] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [amount,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hw _)
  · have hbound (i : ℕ) (hi : i < j) : dist (F i) (F (i+1)) ≤ K * W (i+1) := by
      have hin : i+1 ≤ Nat.dist n m := hi.trans_le hj
      have hs : atStep n m i = atStep n m (i+1) + 1 := by
        simp only [atStep,ite_eq_right hnm]
        unfold Nat.dist at hin
        omega
      change dist (f (atStep n m i)) (f (atStep n m (i+1))) ≤ _
      rw [hs,Real.dist_eq]
      exact hstep _ (lower hin)
    have h := dist_le_range_sum_of_dist_le (f := F) j (fun {i} => hbound i)
    rw [← Finset.mul_sum] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [amount,Finset.sum_range_succ']
    exact le_add_of_nonneg_right (hw _)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ}
    {n m j : ℕ → ℕ} {t : ℕ → ℝ}

theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hj : ∀ i, j i ≤ Nat.dist (n i) (m i))
    (hnQ : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (mesh s₀ ℓ (n i))) Q)
    (hcost : Tendsto (fun i => amount (cost H β s₀ ℓ) (n i) (m i) (j i)) atTop (𝓝 0))
    (ht : ∀ i, t i ∈ Set.Icc (time s₀ ℓ (atStep (n i) (m i) (j i)))
      (time s₀ ℓ (atStep (n i) (m i) (j i)) + ℓ)) :
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (spacing (t i))) Q := by
  let b (i : ℕ) := atStep (n i) (m i) (j i)
  let a := spacing ∘ t
  have hmin : Tendsto (fun i => min (n i) (m i)) atTop atTop := tendsto_atTop.mpr fun N =>
    ((hn.eventually_ge_atTop N).and (hm.eventually_ge_atTop N)).mono fun _ h => le_min h.1 h.2
  have hb : Tendsto b atTop atTop := tendsto_atTop_mono (fun i => lower (hj i)) hmin
  have ht' : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun i => (ht i).1) ((tendsto_time s₀ hℓ).comp hb)
  have ha : Vanishing a := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht'
  have hQ : Q ∈ clusterLaws ν S p := ⟨mesh s₀ ℓ ∘ n, (vanishing_mesh s₀ hℓ).comp hn, hnQ.1⟩
  have hread (l : Separate.Test) :
      Tendsto (fun i => measurement ν S p l (a i)) atTop (𝓝 (Separate.read l Q)) := by
    let f (i : ℕ) := measurement ν S p l (mesh s₀ ℓ i)
    obtain ⟨K,hK⟩ := speed (observe := measurement ν S p) s₀ hℓ hβ hH hv l
    let C := max K 0
    obtain ⟨N,hN⟩ := eventually_atTop.mp hK
    have hlim := hcost.const_mul C
    rw [mul_zero] at hlim
    have hδ : Tendsto (fun i => f (b i) - f (n i)) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
      filter_upwards [hmin.eventually_ge_atTop N] with i hi
      refine prefix_bound (hH.cost_nonneg β s₀) (le_max_right _ _) (hj i) ?_
      intro k hk
      exact (hN k (hi.trans hk)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hH.cost_nonneg β s₀ k))
    have hstart : Tendsto (fun i => f (n i)) atTop (𝓝 (Separate.read l Q)) :=
      Separate.sync hnQ l
    have hmesh : Tendsto (fun i => f (b i)) atTop (𝓝 (Separate.read l Q)) := by
      simpa only [sub_add_cancel,zero_add] using hδ.add hstart
    have hpartial := (hv l).tendsto_sub (s₀ := s₀) hℓ hβ hH hb (Eventually.of_forall ht)
    simpa only [f, a, mesh, Function.comp_apply, sub_add_cancel, zero_add] using hpartial.add hmesh
  apply probe_limit_of_tendsto hν hS hp ha
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  obtain ⟨ρ,P,hρ,hP,_⟩ := probe_extract hν hS hp (ha.comp hσ)
  have hsub := hσ.comp hρ.tendsto_atTop
  have hcl : P ∈ clusterLaws ν S p := ⟨a ∘ σ ∘ ρ, ha.comp hsub,hP.1⟩
  have he := Separate.eq hν hS hp hcl hQ (fun l =>
    tendsto_nhds_unique (Separate.sync hP l) ((hread l).comp hsub))
  exact ⟨ρ, he ▸ hP.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
