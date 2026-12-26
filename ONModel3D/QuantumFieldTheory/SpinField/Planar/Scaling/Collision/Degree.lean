module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Collapse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Band

/-! A finite highest charge follows from the strict single-leg deficit.
The Euler readings on the sampled stacks are nonnegative for either
sign of the total dose. Their limiting inequality compares the two
ways of distributing a pair of positive labels over the replicas. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Filter QFTInfra.Foundation
open Collision.Ring (Stack)
open scoped Topology

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {b : ℕ → ℝ}
  {Δ s : ℝ}

theorem Degree.pair (h : Input ν X z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b)
    (hs : 0 ≤ s) (hs' : s < 1) (he : Lower.slope ν z Δ = 2*s^2)
    {A : Evolution.Band} {P N : List (Point 2)} (hf : Degree.Fits A P N)
    (hn : Degree.Separated A P N) :
    |Degree.same ν z P N| ≤ s * Degree.different ν z P N := by
  have hr := Evolution.origin_rates h hg hu hb
  rw [he] at hr
  apply Terminal.Matrix.bound_of_euler hs hs'
  intro T
  obtain ⟨Q,hQ⟩ := Evolution.budget_for h.toRegular hg T
  obtain ⟨err,herr,ht⟩ := Evolution.euler h hu hb hr Q A (P.length+N.length) (1,1) T
  refine ⟨err,herr,?_⟩
  filter_upwards [ht] with n hstep
  obtain ⟨D,hD⟩ := hstep Stack.empty (Evolution.Fits.empty Q A)
    (by rw [Stack.empty_total,add_zero];exact hQ)
  obtain ⟨_,hfine⟩ := hD.bound.exists
  exact ge_of_tendsto (Degree.empty_limit h.toRegular hg hn.disjoint hf.ne_zero _)
    (Degree.estimate h.toRegular hf hn hD.prob hfine)

theorem Degree.comparison (h : Input ν X z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b)
    (hs : 0 ≤ s) (hs' : s < 1) (he : Lower.slope ν z Δ = 2*s^2) :
    Terminal.Comparison b s := by
  intro k
  have hf := Degree.same_limit h hg hu hb k
  have hn := (Degree.different_limit h hg hu hb k).const_mul s
  have ht : Terminal.same b k / 2^(k+(k+2)) ≤ s * (Terminal.different b k / 2^(k+(k+2))) := by
    refine le_of_tendsto_of_tendsto hf hn ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
      with u hu₀ hu₁
    obtain ⟨A,hA,hsA⟩ := Degree.band k hu₀ hu₁
    exact (le_abs_self _).trans (Degree.pair h hg hu hb hs hs' he hA hsA)
  rw [← mul_div_assoc] at ht
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^(k+(k+2)))).mp ht

theorem Input.finite_degree (h : Input ν X z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) :
    ∃ d : ℕ, Terminal.Degree b d := by
  obtain ⟨s,hs,hs',he⟩ := Evolution.parameter h hg hu hb
  have hc := Degree.comparison h hg hu hb hs hs' he
  obtain ⟨d,hd,_⟩ := Terminal.degree_of_comparison (hb.nonneg h) hb.zero (hb.one hu)
    (hb.succ_le h hu) hs' hc
  exact ⟨d,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
