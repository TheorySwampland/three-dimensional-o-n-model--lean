module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Radial
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Cone

/-! The rotation invariant case of a continuum profile, for the flat limits of
large-charge/exponent.md. The two monotonicity conditions make the profile
continuous, so on the axis its two bounds agree. A countable dense set of
rotations then gives the profile of the Euclidean radius almost everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory Set TopologicalSpace QFTInfra.Foundation
open Critical (RealTest windowTransform ae_frequency_pos)
open Spectral
open ConstructiveQFT.Model.Ising3D.ScalingLimit (radius)
open scoped Topology

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {B : ℝ → ℝ} {u h : Point 2 → ℝ}

theorem radius_pos {q : Point 2} (hq : q ≠ 0) : 0 < radius q := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hq
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩)

theorem radius_smul {t : ℝ} (ht : 0 ≤ t) (q : Point 2) : radius (t • q) = t * radius q := by
  simp only [radius,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]

theorem continuous_radius : Continuous (radius : Point 2 → ℝ) := by
  unfold radius
  fun_prop

/-- One monotonicity bounds the jumps from each side. -/
theorem continuousOn_profile (ha : AntitoneOn B (Ioi 0))
    (hm : MonotoneOn (fun t => t ^ 2 * B t) (Ioi 0)) : ContinuousOn B (Ioi 0) := by
  intro t ht
  have ht' : t ≠ 0 := (mem_Ioi.mp ht).ne'
  have hl : Tendsto (fun s : ℝ => t ^ 2 * B t / s ^ 2) (𝓝[Ioi 0] t) (𝓝 (B t)) := by
    have hc : ContinuousAt (fun s : ℝ => t ^ 2 * B t / s ^ 2) t :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht')
    have he : t ^ 2 * B t / t ^ 2 = B t := by field_simp
    exact (he ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  have hk : Tendsto (fun _ : ℝ => B t) (𝓝[Ioi 0] t) (𝓝 (B t)) := tendsto_const_nhds
  have h₁ := hk.min hl
  have h₂ := hk.max hl
  rw [min_self] at h₁
  rw [max_self] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with s hs
  all_goals
    have hs' : 0 < s ^ 2 := pow_pos hs 2
    rcases le_total s t with hst | hst
  · exact min_le_of_left_le (ha hs ht hst)
  · exact min_le_of_right_le ((div_le_iff₀' hs').mpr (hm ht hs hst))
  · exact le_max_of_le_right ((le_div_iff₀' hs').mpr (hm hs ht hst))
  · exact le_max_of_le_left (ha ht hs hst)

/-- The narrow-cone comparison for a continuous axial profile. -/
theorem ae_eq_profile (hc : ContinuousOn B (Ioi 0))
    (hs : ∀ᵐ q ∂volume, B (oneNorm q) ≤ h q ∧ h q ≤ B ‖q‖)
    (hr : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 → Q.det = 1 →
      ∀ᵐ q ∂volume, h (Q.mulVec q) = h q) :
    ∀ᵐ q ∂volume, h q = B (radius q) := by
  let P (q : Point 2) (Q : ProperRotation) :=
    B (oneNorm (Q.val.mulVec q)) ≤ h q ∧ h q ≤ B ‖Q.val.mulVec q‖
  have ht (Q : ProperRotation) : ∀ᵐ q ∂volume, P q Q := by
    filter_upwards [(preserving_rotation Q.val Q.property.1
      Q.property.2).quasiMeasurePreserving.ae hs, hr Q.val Q.property.1 Q.property.2] with q hq he
    rwa [he] at hq
  have : Nonempty ProperRotation := ⟨⟨1, by simp⟩⟩
  have : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
  filter_upwards [ae_all_iff.mpr fun n => ht (denseSeq ProperRotation n), ae_frequency_pos]
    with q hq hp
  have hm : Continuous fun Q : ProperRotation => Q.val.mulVec q :=
    continuous_subtypeVal.matrix_mulVec continuous_const
  have hn (Q : ProperRotation) : 0 < ‖Q.val.mulVec q‖ := by
    refine norm_pos_iff.mpr fun h0 => norm_pos_iff.mp hp ?_
    have he := congrArg Q.val.transpose.mulVec h0
    rwa [Matrix.mulVec_mulVec,Q.property.1,Matrix.one_mulVec,Matrix.mulVec_zero] at he
  have hclosed : IsClosed {Q | P q Q} :=
    (isClosed_le (hc.comp_continuous (continuous_oneNorm.comp hm)
      fun Q => (hn Q).trans_le (norm_le_oneNorm _)) continuous_const).inter
      (isClosed_le continuous_const (hc.comp_continuous hm.norm hn))
  obtain ⟨Q,h₁,h₂⟩ := exists_axis_rotation q
  have he := (denseRange_denseSeq ProperRotation).induction_on (p := P q) Q hclosed hq
  have ho : oneNorm (Q.val.mulVec q) = radius q := by
    rw [radius,← h₁,Real.sqrt_sq ((norm_nonneg _).trans (norm_le_oneNorm _))]
  have hi : ‖Q.val.mulVec q‖ = radius q := by
    rw [radius,← h₂,Real.sqrt_sq (norm_nonneg _)]
  unfold P at he
  rw [ho,hi] at he
  exact le_antisymm he.2 he.1

theorem ContinuumProfile.nonneg_ae (h : ContinuumProfile μ b B u) : 0 ≤ᵐ[volume] u := by
  filter_upwards [h.bound,ae_frequency_pos] with q hq hp
  exact (h.nonneg _ (hp.trans_le (norm_le_oneNorm q))).trans hq.1

theorem symmetrize_window (f : RealTest)
    (hi : Integrable fun q => u q * ‖windowTransform f q‖ ^ 2) :
    Integrable (fun q => symmetrize u q * ‖windowTransform f q‖ ^ 2) ∧
      (∫ q, symmetrize u q * ‖windowTransform f q‖ ^ 2) =
        ∫ q, u q * ‖windowTransform f q‖ ^ 2 := by
  let g (q : Point 2) := u q * ‖windowTransform f q‖ ^ 2
  have he : (fun q => symmetrize u q * ‖windowTransform f q‖ ^ 2) =
      fun q => (g q + g (-q)) / 2 := by
    funext q
    simp only [g,symmetrize,norm_windowTransform_neg]
    ring
  have hn : Integrable fun q => g (-q) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
  rw [he]
  refine ⟨(hi.add hn).div_const 2,?_⟩
  rw [integral_div,integral_add hi hn,integral_neg_eq_self g volume,add_self_div_two]

theorem ContinuumProfile.symm (h : ContinuumProfile μ b B u) :
    ContinuumProfile μ b B (symmetrize u) := by
  have hn := (Measure.measurePreserving_neg (volume : Measure (Point 2))).quasiMeasurePreserving
  refine ⟨h.nonneg,h.decreasing,h.weighted,?_,?_,
    fun f hf => (symmetrize_window f (h.integrable f hf)).1,
    fun f hf => (h.variance f hf).trans (symmetrize_window f (h.integrable f hf)).2.symm⟩
  · refine ((h.measurable.add (h.measurable.comp_quasiMeasurePreserving hn)).mul_const
      ((2:ℝ)⁻¹)).congr ?_
    exact Eventually.of_forall fun q => (div_eq_mul_inv _ _).symm
  · filter_upwards [h.bound,hn.ae h.bound] with q hq hr
    have he : oneNorm (-q) = oneNorm q := by simp [oneNorm]
    rw [he,norm_neg] at hr
    rw [symmetrize]
    constructor <;> linarith [hq.1,hq.2,hr.1,hr.2]

theorem ContinuumProfile.rotation (h : ContinuumProfile μ b B u)
    (he : ∀ q, u (-q) = u q) (hr : RotationalVariance μ b)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1) :
    ∀ᵐ q ∂volume, u (Q.mulVec q) = u q := by
  have hi (f : RealTest) (hf : HasCompactSupport (⇑f)) :=
    (integrable_rotation_density_iff Q hQ hd u f).mpr (h.integrable _ (compact_rotation _ _ hf))
  obtain ⟨f,hf,hcover⟩ := exists_window_cover
  have hw (n : ℕ) := ae_eq_window_density hi h.integrable
    ((preserving_rotation Q hQ hd).quasiMeasurePreserving.ae h.nonneg_ae) h.nonneg_ae
    (fun q => by rw [Matrix.mulVec_neg,he]) he (fun g hg => by
      rw [integral_rotation_density Q hQ hd u g,← h.variance _ (compact_rotation _ _ hg),
        ← h.variance g hg]
      exact hr _ _ (by rw [Matrix.det_transpose,hd]) g hg) (f n) (hf n)
  filter_upwards [ae_all_iff.mpr hw] with q hq
  obtain ⟨n,hn⟩ := hcover q
  exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)) (hq n)

/-- The even part of an invariant profile is the axial profile of the radius. -/
theorem ContinuumProfile.symm_eq (h : ContinuumProfile μ b B u) (hr : RotationalVariance μ b) :
    ∀ᵐ q ∂volume, symmetrize u q = B (radius q) :=
  ae_eq_profile (continuousOn_profile h.decreasing h.weighted) h.symm.bound
    (h.symm.rotation (symmetrize_neg u) hr)

theorem ContinuumProfile.radial (h : ContinuumProfile μ b B u) (hr : RotationalVariance μ b) :
    ContinuumProfile μ b B fun q => B (radius q) := by
  have he := h.symm_eq hr
  have hw (f : RealTest) : (fun q => symmetrize u q * ‖windowTransform f q‖ ^ 2) =ᵐ[volume]
      fun q => B (radius q) * ‖windowTransform f q‖ ^ 2 := by
    filter_upwards [he] with q hq
    rw [hq]
  refine ⟨h.nonneg,h.decreasing,h.weighted,h.symm.measurable.congr he,?_,
    fun f hf => (h.symm.integrable f hf).congr (hw f),
    fun f hf => (h.symm.variance f hf).trans (integral_congr_ae (hw f))⟩
  filter_upwards [he,h.symm.bound] with q hq hb
  rwa [hq] at hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
