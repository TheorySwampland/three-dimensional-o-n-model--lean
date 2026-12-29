module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Strong approximation by row-dependent cylinder readings gives
the same plane vector after the mesh embedding. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reading

open Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem norm_sub_sq_of_ae {x y : Lp ℂ 2 ν.toMeasure}
    {f g : SpinConfiguration 2 → ℂ} (hf : ⇑x =ᵐ[ν.toMeasure] f)
    (hg : ⇑y =ᵐ[ν.toMeasure] g) :
    ‖x - y‖^2 = ∫ σ, ‖f σ - g σ‖^2 ∂ν.toMeasure := by
  calc
    _ = ∫ σ, ‖(x - y) σ‖^2 ∂ν.toMeasure := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
      simp_rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      simp_rw [← Complex.ofReal_pow]
      change (∫ σ, ((‖(x - y) σ‖^2 : ℝ) : ℂ) ∂ν.toMeasure).re = _
      rw [integral_complex_ofReal (f := fun σ => ‖(x - y) σ‖^2), Complex.ofReal_re]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub x y, hf, hg] with σ h h₁ h₂
      rw [h, Pi.sub_apply, h₁, h₂]

private theorem tendsto_norm_sub {x y : ℕ → Lp ℂ 2 ν.toMeasure}
    {f g : ℕ → SpinConfiguration 2 → ℂ} (hf : ∀ n, ⇑(x n) =ᵐ[ν.toMeasure] f n)
    (hg : ∀ n, ⇑(y n) =ᵐ[ν.toMeasure] g n)
    (h : Tendsto (fun n => ∫ σ, ‖f n σ - g n σ‖^2 ∂ν.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun n => ‖x n - y n‖) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ‖x n - y n‖^2) atTop (𝓝 0) :=
    h.congr fun n => (norm_sub_sq_of_ae (hf n) (hg n)).symm
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

variable {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    (hν : IsFreeBoundaryState betaChi ν) (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (u : Light.Ultra.sections (Light.Plane.family ν)) (r : ℕ → Reading)

include hu

private theorem embed_of_norm
    (h : Tendsto (fun n => ‖(u.val n).val - ((r n).lattice ν).val‖) atTop (𝓝 0)) :
    Light.Plane.embed hν hv (Light.Ultra.vector U u) = Light.Ultra.vector V (waveSeq r) := by
  rw [← embed_latticeSeq hν hv r]
  congr 1
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  exact tendsto_nhds_unique (Light.Ultra.norm_vector U (u - latticeSeq ν r)) (h.mono_left hu)

theorem embed_latticeSeq_of_integral
    (h : Tendsto (fun n => ∫ σ, ‖(u.val n).val σ - ((r n).value σ : ℂ)‖^2
      ∂ν.toMeasure) atTop (𝓝 0)) :
    Light.Plane.embed hν hv (Light.Ultra.vector U u) = Light.Ultra.vector V (waveSeq r) := by
  apply embed_of_norm hν hu hv u r
  exact tendsto_norm_sub (fun _ => EventuallyEq.rfl) (fun n => (r n).lattice_ae ν) h

theorem embed_latticeSeq_of_integral_trans (W : ℕ → SpinConfiguration 2 → ℝ)
    (hW : ∀ n, Measurable[Recovery.Plane.face] (W n))
    (hb : ∀ n σ, |W n σ| ≤ 1)
    (hr : Tendsto (fun n => ∫ σ, ((r n).value σ - W n σ)^2 ∂ν.toMeasure) atTop (𝓝 0))
    (hw : Tendsto (fun n => ∫ σ, ‖(u.val n).val σ - (W n σ : ℂ)‖^2 ∂ν.toMeasure)
      atTop (𝓝 0)) :
    Light.Plane.embed hν hv (Light.Ultra.vector U u) = Light.Ultra.vector V (waveSeq r) := by
  let F (n : ℕ) (σ : SpinConfiguration 2) : ℂ := W n σ
  have hm (n : ℕ) : MemLp (F n) 2 ν.toMeasure := by
    have hf : Measurable (F n) :=
      Complex.continuous_ofReal.measurable.comp ((hW n).mono Recovery.Plane.face_le le_rfl)
    exact MemLp.of_bound hf.aestronglyMeasurable 1
      (.of_forall fun σ => by simpa only [F, Complex.norm_real, Real.norm_eq_abs] using hb n σ)
  let w (n : ℕ) := (hm n).toLp (F n)
  have hae (n : ℕ) : ⇑(w n) =ᵐ[ν.toMeasure] F n := (hm n).coeFn_toLp
  have huW : Tendsto (fun n => ‖(u.val n).val - w n‖) atTop (𝓝 0) :=
    tendsto_norm_sub (fun _ => EventuallyEq.rfl) hae hw
  have hrW : Tendsto (fun n => ‖((r n).lattice ν).val - w n‖) atTop (𝓝 0) := by
    apply tendsto_norm_sub (fun n => (r n).lattice_ae ν) hae
    simpa only [F, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hr
  apply embed_of_norm hν hu hv u r
  have hsum := huW.add hrW
  rw [zero_add] at hsum
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsum
  simpa only [dist_eq_norm, norm_sub_rev (w n) (((r n).lattice ν).val)] using
    dist_triangle ((u.val n).val) (w n) (((r n).lattice ν).val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reading
end
