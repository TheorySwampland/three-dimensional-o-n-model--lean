module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Imaginary time has a closed linear graph. Convergence on both edges
gives uniform convergence on the whole strip, by the three lines theorem. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Reach

open Complex Filter Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → H →ₗᵢ[ℂ] H} {θ : ℝ} {v w x y : H}

/-- An intertwining isometry carries both ends of the strip. -/
theorem map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : ℝ → E →ₗᵢ[ℂ] E}
    (L : H →ₗᵢ[ℂ] E) (hL : ∀ t x, L (U t x) = V t (L x))
    (h : Reach (fun t => U t) x y θ) : Reach (fun t => V t) (L x) (L y) θ := by
  obtain ⟨F,hd,hc,⟨C,hC⟩,h₀,h₁⟩ := h
  refine ⟨L ∘ F,L.toContinuousLinearMap.differentiable.comp_differentiableOn hd,
    L.continuous.comp_continuousOn hc,⟨C,fun z hz hz' => (L.norm_map _).trans_le (hC z hz hz')⟩,
    fun t => (congrArg L (h₀ t)).trans (hL t x),fun t => (congrArg L (h₁ t)).trans (hL t y)⟩

theorem smul (a : ℂ) (h : Reach (fun t => U t) x y θ) : Reach (fun t => U t) (a • x) (a • y) θ := by
  obtain ⟨F,hd,hc,⟨C,hC⟩,h₀,h₁⟩ := h
  refine ⟨fun z => a • F z,hd.const_smul _,hc.const_smul _,⟨‖a‖*C,fun z hz hz' => ?_⟩,
    fun t => ?_,fun t => ?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC z hz hz') (norm_nonneg _)
  · exact (congrArg (a • ·) (h₀ t)).trans (map_smul (U t) a x).symm
  · exact (congrArg (a • ·) (h₁ t)).trans (map_smul (U t) a y).symm

theorem add (h : Reach (fun t => U t) v w θ) (h' : Reach (fun t => U t) x y θ) :
    Reach (fun t => U t) (v+x) (w+y) θ := by
  simpa only [neg_one_smul,sub_neg_eq_add] using h.sub (h'.smul (-1))

theorem zero (U : ℝ → H →ₗᵢ[ℂ] H) (θ : ℝ) : Reach (fun t => U t) 0 0 θ :=
  ⟨fun _ => 0,differentiableOn_const _,continuousOn_const,⟨0,fun _ _ _ => le_of_eq (norm_zero)⟩,
    fun t => (map_zero (U t)).symm,fun t => (map_zero (U t)).symm⟩

/-- A strong limit at both boundaries gives another orbit at imaginary time. -/
theorem closed [CompleteSpace H] {X Y : ℕ → H} (hθ : 0 < θ) (hx : Tendsto X atTop (𝓝 x))
    (hy : Tendsto Y atTop (𝓝 y)) (h : ∀ n, Reach (fun t => U t) (X n) (Y n) θ) :
    Reach (fun t => U t) x y θ := by
  choose F hd hc hb h₀ h₁ using h
  choose C hC using hb
  let D := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ θ}
  have hs : UniformCauchySeqOn F atTop D := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (ε/2) (half_pos hε)
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε/2) (half_pos hε)
    refine ⟨max N M,fun m hm n hn z hz => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    have he : (ε/2) ^ (1 - z.im/θ) * (ε/2) ^ (z.im/θ) = ε/2 := by
      rw [← Real.rpow_add (half_pos hε),sub_add_cancel,Real.rpow_one]
    refine le_trans ?_ he.le
    refine three_lines (f := fun z => F m z - F n z) hθ ((hd m).sub (hd n)) ((hc m).sub (hc n))
      ⟨C m + C n,fun u hu hu' => (norm_sub_le _ _).trans (add_le_add (hC m u hu hu') (hC n u hu hu'))⟩
      (fun t => ?_) (fun t => ?_) hz.1 hz.2
    · rw [h₀,h₀,← map_sub,LinearIsometry.norm_map,← dist_eq_norm]
      exact (hN m (le_of_max_le_left hm) n (le_of_max_le_left hn)).le
    · rw [h₁,h₁,← map_sub,LinearIsometry.norm_map,← dist_eq_norm]
      exact (hM m (le_of_max_le_right hm) n (le_of_max_le_right hn)).le
  let G (z : ℂ) := limUnder atTop fun n => F n z
  have ht (z) (hz : z ∈ D) : Tendsto (fun n => F n z) atTop (𝓝 (G z)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hs.cauchySeq hz))
  have hu := hs.tendstoUniformlyOn_of_tendsto ht
  have hm : {z : ℂ | 0 < z.im ∧ z.im < θ} ⊆ D := fun _ hz => ⟨hz.1.le,hz.2.le⟩
  have ho : IsOpen {z : ℂ | 0 < z.im ∧ z.im < θ} :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  refine ⟨G,(hu.mono hm).tendstoLocallyUniformlyOn.differentiableOn (.of_forall hd) ho,
    hu.continuousOn (.of_forall hc),?_,fun t => ?_,fun t => ?_⟩
  · obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one).exists
    exact ⟨C n+1,fun z hz hz' => (norm_le_norm_add_const_of_dist_le
      (hn z ⟨hz,hz'⟩).le).trans (add_le_add_left (hC n z hz hz') 1)⟩
  · exact tendsto_nhds_unique (ht t (by simp [D,hθ.le]))
      ((((U t).continuous.tendsto _).comp hx).congr fun n => (h₀ n t).symm)
  · exact tendsto_nhds_unique (ht (t + θ * I) (by simp [D,hθ.le]))
      ((((U t).continuous.tendsto _).comp hy).congr fun n => (h₁ n t).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Reach
