module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Unique.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump

/-! The two centers and the charge are fixed. The upper limit along
any two shrinking sequences lies below the lower limit along any other
pair. No common choice of a radius sequence is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open Critical Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem compare_limit (hi : HasProducts μ) (ht : Translation μ)
    (hs : Smoothing) (hc : Comparison μ) (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    {f g p q : ℕ → RealTest} (hf : Concentrates f x) (hg : Concentrates g y)
    (hp : Concentrates p x) (hq : Concentrates q y)
    (hb : IsBoundedUnder (· ≥ ·) atTop (fun j => repeated μ k (f j) (g j)))
    (hb' : IsBoundedUnder (· ≤ ·) atTop (fun j => repeated μ k (p j) (q j))) :
    limsup (fun j => repeated μ k (f j) (g j)) atTop ≤
      liminf (fun j => repeated μ k (p j) (q j)) atTop := by
  obtain ⟨δ,C,hδ,hbound⟩ := limsup_le_bump hi ht hs hc k hxy hf hg hb
  let a := limsup (fun j => repeated μ k (f j) (g j)) atTop
  have h₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ => a - C*(2*r)) (𝓝[>] 0) (𝓝 a) := by
    simpa only [mul_zero,sub_zero] using ((h₀.const_mul 2).const_mul C).const_sub a
  refine le_of_tendsto hlim ?_
  have hsmall := (h₀.const_mul 2).eventually_lt_const (by rwa [mul_zero] : (2:ℝ)*0 < δ)
  filter_upwards [self_mem_nhdsWithin,hsmall] with r hr hr'
  change 0 < r at hr
  refine le_liminf_of_le hb'.isCoboundedUnder_ge ?_
  filter_upwards [hp.eventually_bump hr,hq.eventually_bump hr] with j hj hj'
  exact sub_le_iff_le_add.mpr (hbound hr hr'.le hj hj')

/-- All positive windows with shrinking support and unit mass give the
same repeated-window limit. The reference bumps merely name its value. -/
theorem unique (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ)
    (ht : Translation μ) (hs : Smoothing) (hc : Comparison μ) : Unique μ := by
  intro k x y hxy
  have hx := bump_concentrates x
  have hy := bump_concentrates y
  have href := h.repeated_bounded hu hxy hx hy k
  have hi := hasProducts_limit h.limit
  refine ⟨limsup (fun j => repeated μ k (bump x j) (bump y j)) atTop,?_⟩
  intro f g hf hg
  have hb := h.repeated_bounded hu hxy hf hg k
  have h₁ := compare_limit hi ht hs hc k hxy hx hy hf hg href.2 hb.1
  have h₂ := compare_limit hi ht hs hc k hxy hf hg hx hy hb.2 href.1
  exact tendsto_of_le_liminf_of_limsup_le h₁
    (h₂.trans (liminf_le_limsup href.1 href.2)) hb.1 hb.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
