module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabIntegral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabLimit
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Tactic.Ring

/-! The two-index slab pairings give strong time-zero limits and their translated covariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Collision Filter MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open Recovery.Plane (stationary)
open Recovery.Plane.Embedding (pull)
open scoped ContDiff InnerProductSpace Topology

private theorem natPair_fst_tendsto : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst

private theorem natPair_snd_tendsto : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd

private theorem cauchy_of_inner_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ℕ → H} {c : ℝ}
    (h : Tendsto (fun nm : ℕ × ℕ => (⟪v nm.1,v nm.2⟫_ℂ).re) atTop (𝓝 c)) :
    CauchySeq v := by
  have hdiag : Tendsto (fun n => ‖v n‖ ^ 2) atTop (𝓝 c) := by
    exact (h.comp tendsto_atTop_diagonal).congr fun n =>
      (norm_sq_eq_re_inner (𝕜 := ℂ) (v n)).symm
  have ht := ((hdiag.comp natPair_fst_tendsto).sub (h.const_mul 2)).add
    (hdiag.comp natPair_snd_tendsto)
  rw [show c - 2 * c + c = 0 by ring] at ht
  have hsq : Tendsto (fun nm : ℕ × ℕ => dist (v nm.1) (v nm.2) ^ 2) atTop (𝓝 0) :=
    ht.congr fun _ => by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ)]
      rfl
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg, Real.sqrt_zero]
    using (Real.continuous_sqrt.tendsto 0).comp hsq

variable {Q : FieldLaw 2} {M : MomentFamily 2} {q : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {f g : Plane → ℝ}

theorem slab_trace_exists (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hq : 0 < q) (h2 : q < 2) (hy : 0 < line Q 1)
    (hmajor : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    ∃ Y : Recovery.Plane.space Q,
      Tendsto (fun n => fieldLeg hm (slabTest n hf hfc)) atTop (𝓝 Y.val) := by
  let v (n : ℕ) := fieldLeg hm (slabTest n hf hfc)
  have ht := Transfer.planePair_slab_limit hν hS hp hQ hq h2 hy hmajor
    hf.continuous hf.continuous hfc hfc 0
  have hc : CauchySeq v := by
    apply cauchy_of_inner_limit
    refine ht.congr fun nm => ?_
    change _ = (⟪v nm.1,v nm.2⟫_ℂ).re
    rw [show ⟪v nm.1,v nm.2⟫_ℂ = _ from
      fieldLeg_slab_pair hν hS ha hl hp hQ hm hf hfc hf hfc nm.1 nm.2 hq h2 hy hmajor,
      Complex.ofReal_re]
    simp only [zero_add]
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨⟨Y,mem_planeSpace_of_slab_limit hm hf hfc hY⟩,hY⟩

theorem slab_trace_timeShift_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hq : 0 < q) (h2 : q < 2) (hy : 0 < line Q 1)
    (hmajor : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q))
    {Y Z : Recovery.Plane.space Q}
    (hY : Tendsto (fun n => fieldLeg hm (slabTest n hf hfc)) atTop (𝓝 Y.val))
    (hZ : Tendsto (fun n => fieldLeg hm (slabTest n hg hgc)) atTop (𝓝 Z.val)) (s : ℝ) :
    ⟪Y.val, pull (stationary hν hS ha hl (Pi.single 0 s)) Z.val⟫_ℂ =
      (Transfer.planePair Q f g s : ℂ) := by
  let U := pull (stationary hν hS ha hl (Pi.single 0 s))
  have hi := (hY.comp natPair_fst_tendsto).inner (𝕜 := ℂ)
    ((U.continuous.tendsto _).comp (hZ.comp natPair_snd_tendsto))
  have ht := (Complex.continuous_ofReal.tendsto _).comp
    (Transfer.planePair_slab_limit hν hS hp hQ hq h2 hy hmajor
      hf.continuous hg.continuous hfc hgc s)
  exact tendsto_nhds_unique hi (ht.congr fun nm =>
    (fieldLeg_slab_timeShift_pair hν hS ha hl hp hQ hm hf hfc hg hgc s nm.1 nm.2 hq h2 hy hmajor).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
