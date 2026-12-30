module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Smear
public import UniqueCFT.Entropy.WordTransport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Mollify
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic.Linarith

/-! Smooth local operators create a dense set of vectors from the vacuum, and
the averages of an operator with shrinking weights converge strongly. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open scoped Topology ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {M N : VonNeumannAlgebra H} {X : H →L[ℂ] H} {Ω : H}

/-- A smooth weight of mass one near zero reproduces a continuous orbit. -/
theorem smear_close (hU : Group U) (hs : Strong U) (X : H →L[ℂ] H) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (F : Finset H) : ∃ (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g),
      (∀ t, g t ≠ 0 → |t| < δ) ∧ ∀ v ∈ F, ‖smear hU hs X g hg.continuous hc v - X v‖ ≤ ε := by
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v ∈ F, ‖moved U X t v - X v‖ ≤ ε := by
    refine (Finset.eventually_all F).mpr fun v _ => ?_
    have h := (hU.moved_continuous hs X v).tendsto 0
    rw [hU.moved_zero] at h
    filter_upwards [Metric.tendsto_nhds.mp h ε hε] with t ht
    rw [← dist_eq_norm]
    exact ht.le
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hn
  let ρ := min r δ
  have hρ : 0 < ρ := lt_min hr hδ
  let f : ContDiffBump (0:ℝ) := ⟨ρ/2,ρ,half_pos hρ,half_lt_self hρ⟩
  let g := f.normed volume
  have hg : ContDiff ℝ ∞ g := f.contDiff_normed
  have hc : HasCompactSupport g := f.hasCompactSupport_normed
  have hsupp (t : ℝ) (ht : g t ≠ 0) : |t| < ρ := by
    have h : t ∈ Function.support g := ht
    rw [f.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at h
    exact h
  refine ⟨g,hg,hc,fun t ht => (hsupp t ht).trans_le (min_le_right _ _),fun v hv => ?_⟩
  have hi := hU.smear_integrable hs X hg.continuous hc v
  have hj : Integrable fun t => g t • X v := (hg.continuous.integrable_of_hasCompactSupport hc).smul_const _
  have he : ∫ t, g t • X v = X v := by
    rw [integral_smul_const,f.integral_normed,one_smul]
  rw [smear_apply,← he,← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle (t : ℝ) : ‖g t • moved U X t v - g t • X v‖ ≤ g t * ε := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (f.nonneg_normed t)]
    by_cases ht : g t = 0
    · have ht' : f.normed volume t = 0 := ht
      simp only [ht,ht',zero_mul,le_refl]
    · refine mul_le_mul_of_nonneg_left (hb ?_ v hv) (f.nonneg_normed t)
      rw [Real.dist_eq,sub_zero]
      exact (hsupp t ht).trans_le (min_le_left _ _)
  refine (integral_mono (hi.sub hj).norm
    ((hg.continuous.integrable_of_hasCompactSupport hc).mul_const ε) hle).trans_eq ?_
  rw [integral_mul_const,f.integral_normed,one_mul]

/-- The smooth elements create a dense set of vectors if a smaller algebra,
which stays inside for small times, already has the vacuum as a cyclic vector. -/
theorem smooth_dense (hU : Group U) (hs : Strong U) (hM : Cyclic M Ω)
    (hN : ∀ᶠ t in 𝓝 (0:ℝ), conjugate (U t) M ≤ N) :
    Dense ((fun X : H →L[ℂ] H => X Ω) '' (smooth U N : Set (H →L[ℂ] H))) := by
  refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x => ?_)
  refine closure_minimal ?_ isClosed_closure (hM x)
  rintro _ ⟨X,rfl⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hN
  obtain ⟨g,hg,hc,hsupp,he⟩ := smear_close hU hs X.val (half_pos hε) (half_pos hδ) {Ω}
  refine ⟨_,⟨smear hU hs X.val g hg.continuous hc,smear_smooth hU hs hg hc ?_,rfl⟩,?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos hδ)] with s hs' t ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hs'
    have h₁ := hsupp _ ht
    have h₂ : |t| < δ := by
      have := abs_add_le (t - s) s
      rw [sub_add_cancel] at this
      linarith
    refine hd (by rwa [Real.dist_eq,sub_zero]) (mem_conjugate.mpr ?_)
    rw [moved,StarAlgEquiv.symm_apply_apply]
    exact X.property
  · rw [dist_comm,dist_eq_norm]
    exact (he Ω (Finset.mem_singleton_self Ω)).trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
