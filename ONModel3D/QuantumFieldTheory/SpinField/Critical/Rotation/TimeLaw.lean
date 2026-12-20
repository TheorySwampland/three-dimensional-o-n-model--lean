module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Frame
public import NonzeroQFT.HankelLaplace
public import NonzeroQFT.HankelSpectrum

/-! The finite positive energy law of every vector in any reflected
space. A mesh Hankel form is the norm square of a sum of time translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Reconstruction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped InnerProductSpace NNReal

variable {N : ℕ+} {M : MomentFamily N} {R : Reconstruction.Mirror} {P : Region}
  (h : ReflectedSpace M R P) (n : Reconstruction.Normal R P)

/-- Extend the half-line action continuously by its value at zero. -/
def timeAt (t : ℝ) := h.time n (max t 0) (le_max_right _ _)

theorem timeAt_pos (t : ℝ) (ht : 0 ≤ t) : timeAt h n t = h.time n t ht := by
  unfold timeAt
  simp only [max_eq_left ht]

theorem continuous_timeAt (x : h.gram.Space) :
    Continuous (fun t : ℝ => timeAt h n t x) := by
  let f (t : ℝ) : Set.Ici (0:ℝ) := ⟨max t 0,le_max_right _ _⟩
  have hf : Continuous f := (continuous_id.max continuous_const).subtype_mk _
  simpa only [Function.comp_def,timeAt,f] using (h.continuous_time n x).comp hf

theorem timeAt_contraction (x : h.gram.Space) (t : ℝ) : ‖timeAt h n t x‖ ≤ ‖x‖ :=
  h.translate_contraction _ x

theorem timeAt_gram (x y : h.gram.Space) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ⟪timeAt h n s x,timeAt h n t y⟫_ℂ = ⟪x,timeAt h n (s+t) y⟫_ℂ := by
  rw [timeAt_pos h n s hs,timeAt_pos h n t ht,timeAt_pos h n _ (add_nonneg hs ht),
    h.time_add n s t hs ht,mul_apply_eq_comp]
  exact (h.time_selfAdjoint n s hs).isSymmetric _ _

theorem timeAt_real (x : h.gram.Space) {t : ℝ} (ht : 0 ≤ t) :
    ((⟪x,timeAt h n t x⟫_ℂ).re : ℂ) = ⟪x,timeAt h n t x⟫_ℂ := by
  have he := timeAt_gram h n x x (show 0 ≤ t/2 by positivity) (show 0 ≤ t/2 by positivity)
  rw [add_halves] at he
  rw [← he]
  apply Complex.ext
  · rfl
  · exact (inner_self_im (𝕜 := ℂ) _).symm

theorem timeAt_hankel (x : h.gram.Space) (k : ℕ) :
    HankelPositive (fun j => (⟪x,timeAt h n (j/(k:ℝ)) x⟫_ℂ).re) := by
  intro ι _ d c r
  let τ (i : ι) := ((r:ℝ)/2 + (d i:ℝ))/k
  have hτ (i : ι) : 0 ≤ τ i := by unfold τ; positivity
  let u (i : ι) := (c i:ℂ) • timeAt h n (τ i) x
  have he (i j : ι) :
      (⟪u i,u j⟫_ℂ).re = c i*c j* (⟪x,timeAt h n (((r+d i+d j:ℕ):ℝ)/(k:ℝ)) x⟫_ℂ).re := by
    have heq : τ i + τ j = ((r+d i+d j:ℕ):ℝ)/(k:ℝ) := by
      unfold τ
      push_cast
      ring
    simp only [u,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      timeAt_gram h n x x (hτ i) (hτ j),heq,Complex.re_ofReal_mul]
    ring
  have hs : 0 ≤ (⟪∑ i, u i,∑ i, u i⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans_ge (sq_nonneg _)
  rw [sum_inner] at hs
  simpa only [inner_sum,Complex.re_sum,he] using hs

/-- The compact moment representation on each reciprocal integer mesh
and continuity at zero together give the full nonnegative energy spectrum. -/
theorem exists_time_law (x : h.gram.Space) :
    ∃ ρ : FiniteMeasure ℝ≥0, ∀ t : ℝ, 0 ≤ t →
      ⟪x,timeAt h n t x⟫_ℂ =
        ((∫ E : ℝ≥0, Real.exp (-t * E) ∂ρ.toMeasure : ℝ) : ℂ) := by
  have hc : Continuous (fun t : ℝ => (⟪x,timeAt h n t x⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner (continuous_timeAt h n x))
  have hb (t : ℝ) : |(⟪x,timeAt h n t x⟫_ℂ).re| ≤ ‖x‖ * ‖x‖ :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_left (timeAt_contraction h n x t) (norm_nonneg _)))
  obtain ⟨ρ,_,hρ,_⟩ := NonzeroQFT.exists_laplaceExtension_of_meshMoments hc.continuousOn
    (fun k _ => (timeAt_hankel h n x k).exists_hausdorff_measure ⟨_,fun _ => hb _⟩)
  exact ⟨ρ,fun t ht => (timeAt_real h n x ht).symm.trans
    (congrArg Complex.ofReal (hρ t ht).symm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
