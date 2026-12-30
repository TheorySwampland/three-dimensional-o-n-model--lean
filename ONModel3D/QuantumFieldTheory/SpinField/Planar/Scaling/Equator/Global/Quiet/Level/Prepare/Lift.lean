module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Vectors at time zero prepared by a function of the field at positive
times. The square of the norm pairs the function with its reflection. For
exponentials this is the partition function of the reflected exponent, so a
small change of the exponent costs little relative to the norm, however
strong the exponent is. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory Real
open NonGaussian (betaChi)
open Recovery.Plane (future futureSpace planeSpace project reflected_complex mirror_preserving space)
open Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_twice)
open scoped Topology ComplexInnerProductSpace

variable {μ : FieldLaw 2} {f g X U : Field 2 → ℝ} {σ τ r a L : ℝ}

/-- A real square integrable function as a complex vector. -/
def lift (h : MemLp f 2 μ.toMeasure) : Lp ℂ 2 μ.toMeasure := h.ofReal.toLp _

theorem lift_ae (h : MemLp f 2 μ.toMeasure) : ⇑(lift h) =ᵐ[μ.toMeasure] fun ω => (f ω : ℂ) :=
  h.ofReal.coeFn_toLp

theorem lift_sub (h : MemLp f 2 μ.toMeasure) (h' : MemLp g 2 μ.toMeasure) :
    lift h - lift h' = lift (h.sub h') := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (lift h) (lift h'),lift_ae h,lift_ae h',lift_ae (h.sub h')]
    with ω h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄, Pi.sub_apply, Complex.ofReal_sub]

theorem lift_norm_sq (h : MemLp f 2 μ.toMeasure) : ‖lift h‖^2 = ∫ ω, f ω^2 ∂μ.toMeasure := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  refine (integral_re (L2.integrable_inner _ _)).symm.trans (integral_congr_ae ?_)
  filter_upwards [lift_ae h] with ω hω
  rw [hω]
  simp [sq]

theorem lift_future (h : MemLp f 2 μ.toMeasure) (hf : AEStronglyMeasurable[info future] f μ.toMeasure) :
    lift h ∈ futureSpace μ := by
  obtain ⟨F,hF,he⟩ := hf
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨fun ω => (F ω : ℂ),
    Complex.continuous_ofReal.comp_stronglyMeasurable hF,?_⟩
  filter_upwards [lift_ae h,he] with ω h₁ h₂
  rw [h₁, h₂]

theorem project_norm_le (h : MemLp f 2 μ.toMeasure) :
    ‖project μ (lift h)‖^2 ≤ ∫ ω, f ω^2 ∂μ.toMeasure := by
  rw [← lift_norm_sq h]
  gcongr
  exact (planeSpace μ).norm_orthogonalProjectionOnto_apply_le _

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {b : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing b) (hl : Tendsto (fun n => law ν S z (b n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn

/-- The norm of a prepared vector is the reflection form. -/
theorem project_sq (h : MemLp f 2 μ.toMeasure) (hf : AEStronglyMeasurable[info future] f μ.toMeasure) :
    ‖project μ (lift h)‖^2 = ∫ ω, f (zeroMirror ω) * f ω ∂μ.toMeasure := by
  have hz := mirror_preserving hν hS hl
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← reflected_complex hν hS ha hl hn (lift_future h hf) (lift_future h hf), L2.inner_def]
  refine (integral_re (L2.integrable_inner _ _)).symm.trans (integral_congr_ae ?_)
  have he : ⇑(Lp.compMeasurePreservingₗᵢ ℂ zeroMirror hz (lift h))
      =ᵐ[μ.toMeasure] fun ω => (f (zeroMirror ω) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ hz).trans (hz.quasiMeasurePreserving.ae_eq_comp (lift_ae h))
  filter_upwards [he,lift_ae h] with ω h₁ h₂
  rw [h₁, h₂]
  simp [mul_comm]

/-- The square of the norm of a prepared exponential is at least one. -/
theorem one_le_project (hX : MemLp (fun ω => exp (X ω)) 2 μ.toMeasure)
    (hf : AEStronglyMeasurable[info future] X μ.toMeasure) (hi : Integrable X μ.toMeasure)
    (h₀ : (∫ ω, X ω ∂μ.toMeasure) = 0) : 1 ≤ ‖project μ (lift hX)‖^2 := by
  have hz := mirror_preserving hν hS hl
  have hz' := hz.integrable_comp_of_integrable hi
  have h₀' : (∫ ω, X (zeroMirror ω) ∂μ.toMeasure) = 0 := by
    have hm : AEStronglyMeasurable X (μ.toMeasure.map zeroMirror) := by
      rw [hz.map_eq]
      exact hi.aestronglyMeasurable
    have h := integral_map hz.measurable.aemeasurable hm
    rw [hz.map_eq] at h
    exact h.symm.trans h₀
  rw [project_sq hν hS ha hl hn hX (continuous_exp.comp_aestronglyMeasurable hf)]
  have hI : Integrable (fun ω => exp (X (zeroMirror ω)) * exp (X ω)) μ.toMeasure :=
    (hX.comp_measurePreserving hz).integrable_mul hX
  calc (1:ℝ) = ∫ ω, (1 + (X (zeroMirror ω) + X ω)) ∂μ.toMeasure := by
        have h₁ : (∫ ω, (X (zeroMirror ω) + X ω) ∂μ.toMeasure) = 0 :=
          (integral_add hz' hi).trans (by rw [h₀, add_zero]; exact h₀')
        have h₂ := integral_add (integrable_const (1:ℝ)) (hz'.add hi)
        refine Eq.trans ?_ h₂.symm
        change 1 = (∫ _, (1:ℝ) ∂μ.toMeasure) + ∫ ω, (X (zeroMirror ω) + X ω) ∂μ.toMeasure
        rw [h₁]
        simp
    _ ≤ _ := by
        refine integral_mono ((integrable_const _).add (hz'.add hi)) hI fun ω => ?_
        dsimp only
        rw [← exp_add, add_comm]
        exact add_one_le_exp _

/-- A small change of a strong exponent is cheap relative to the norm. -/
theorem project_error (hσ : 0 < σ) (hτ : 0 < τ) (hX : MemLp (fun ω => exp (X ω)) 2 μ.toMeasure)
    (hV : MemLp (fun ω => exp (X ω - U ω)) 2 μ.toMeasure)
    (hXf : AEStronglyMeasurable[info future] X μ.toMeasure)
    (hUf : AEStronglyMeasurable[info future] U μ.toMeasure) (hi : Integrable X μ.toMeasure)
    (h₀ : (∫ ω, X ω ∂μ.toMeasure) = 0) (hXt : Tame μ.toMeasure rate σ X)
    (hUt : Tame μ.toMeasure rate τ U) (hr : 1 ≤ r) (hb : 0 < a) (hb' : 4*a ≤ 1)
    (hL : 2 + ((2*σ)^2 + (r*τ/a)^2) / (2*rate) ≤ r * L) :
    ‖project μ (lift hX) - project μ (lift hV)‖^2 ≤
      16 * a^2 * exp L * ‖project μ (lift hX)‖^2 := by
  have hz := mirror_preserving hν hS hl
  let Y (ω : Field 2) : ℝ := X (zeroMirror ω) + X ω
  have hY : Tame μ.toMeasure rate (2*σ) Y := (hXt.comp hz).add rate_pos hXt
  have hm := measurable_exp.comp (measurable_id (α := ℝ))
  have hsq := project_sq hν hS ha hl hn hX (continuous_exp.comp_aestronglyMeasurable hXf)
  have hZ : (∫ ω, exp (Y ω) ∂μ.toMeasure) = ‖project μ (lift hX)‖^2 := by
    rw [hsq]
    exact integral_congr_ae (.of_forall fun ω => exp_add _ _)
  obtain ⟨h₁,h₂⟩ := hY.tilt_error hUt rate_pos (by positivity) hτ
    (by rw [hZ]; exact one_le_project hν hS ha hl hn hX hXf hi h₀) hr hb hb' hL
  have hYz (ω : Field 2) : Y (zeroMirror ω) = Y ω := by
    change X (zeroMirror (zeroMirror ω)) + X (zeroMirror ω) = X (zeroMirror ω) + X ω
    rw [show zeroMirror (zeroMirror ω) = ω from zeroMirror_twice ω, add_comm]
  have h₃ : Integrable (fun ω => exp (Y ω) * (1 - exp (-U (zeroMirror ω)))^2) μ.toMeasure := by
    refine (hz.integrable_comp_of_integrable h₁).congr (.of_forall fun ω => ?_)
    change exp (Y (zeroMirror ω)) * _ = _
    rw [hYz]
  have h₄ : (∫ ω, exp (Y ω) * (1 - exp (-U (zeroMirror ω)))^2 ∂μ.toMeasure) =
      ∫ ω, exp (Y ω) * (1 - exp (-U ω))^2 ∂μ.toMeasure := by
    have hmm : AEStronglyMeasurable (fun ω => exp (Y ω) * (1 - exp (-U ω))^2)
        (μ.toMeasure.map zeroMirror) := by
      rw [hz.map_eq]
      exact h₁.aestronglyMeasurable
    have h := integral_map hz.measurable.aemeasurable hmm
    rw [hz.map_eq] at h
    rw [h]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    change _ = exp (Y (zeroMirror ω)) * _
    rw [hYz]
  rw [← map_sub, lift_sub, project_sq hν hS ha hl hn _
    ((continuous_exp.comp_aestronglyMeasurable hXf).sub
      (continuous_exp.comp_aestronglyMeasurable (hXf.sub hUf))), ← hZ]
  have hp (ω : Field 2) : (exp (X (zeroMirror ω)) - exp (X (zeroMirror ω) - U (zeroMirror ω))) *
      (exp (X ω) - exp (X ω - U ω)) ≤
      1/2 * (exp (Y ω) * (1 - exp (-U (zeroMirror ω)))^2) + 1/2 * (exp (Y ω) * (1 - exp (-U ω))^2) := by
    have he (x u : ℝ) : exp x - exp (x-u) = exp x * (1 - exp (-u)) := by
      rw [mul_sub, mul_one, ← exp_add, sub_eq_add_neg x u]
    rw [he, he, show exp (Y ω) = exp (X (zeroMirror ω)) * exp (X ω) from exp_add _ _]
    have h := mul_nonneg (mul_pos (exp_pos (X (zeroMirror ω))) (exp_pos (X ω))).le
      (sq_nonneg ((1 - exp (-U (zeroMirror ω))) - (1 - exp (-U ω))))
    linarith only [h]
  have hD := hX.sub hV
  refine (integral_mono ((hD.comp_measurePreserving hz).integrable_mul hD)
    ((h₃.const_mul _).add (h₁.const_mul _)) hp).trans ?_
  change (∫ ω, 1/2 * (exp (Y ω) * (1 - exp (-U (zeroMirror ω)))^2) +
    1/2 * (exp (Y ω) * (1 - exp (-U ω))^2) ∂μ.toMeasure) ≤ _
  rw [integral_add (h₃.const_mul _) (h₁.const_mul _), integral_const_mul, integral_const_mul, h₄]
  linarith only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
